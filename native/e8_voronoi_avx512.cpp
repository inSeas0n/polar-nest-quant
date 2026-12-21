// PolarNestQuant v1.0.0 — Native C++20 AVX-512 & Portable Scalar Engine
// Implements exact 64-bit integer kernels matching Lean 4.37.0 (PolarNestQuant.*)
// plus fused 2E_8 Voronoi dequantize-GEMV in strict IEEE-754 float32 (zero-FMA, 0-ULP parity).

#if defined(_MSC_VER)
#pragma float_control(precise, on, push)
#pragma fp_contract(off)
#endif

#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

#if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
#include <intrin.h>
#elif (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__))
#include <cpuid.h>
#endif

#if defined(__AVX512F__)
#include <immintrin.h>
#endif

#if defined(_WIN32)
#define PNQ_API extern "C" __declspec(dllexport)
#else
#define PNQ_API extern "C" __attribute__((visibility("default")))
#endif

namespace {

// Exact Euclidean floor division and modulo (for b > 0), matching Lean 4 and Python `//`, `%`.
inline int64_t floor_div64(int64_t a, int64_t b) {
    int64_t q = a / b;
    int64_t r = a % b;
    if (r != 0 && ((r < 0) != (b < 0))) {
        q -= 1;
    }
    return q;
}

inline int64_t floor_mod64(int64_t a, int64_t b) {
    int64_t r = a % b;
    if (r != 0 && ((r < 0) != (b < 0))) {
        r += b;
    }
    return r;
}

inline int32_t floor_div32(int32_t a, int32_t b) {
    int32_t q = a / b;
    int32_t r = a % b;
    if (r != 0 && ((r < 0) != (b < 0))) {
        q -= 1;
    }
    return q;
}

inline int64_t abs64(int64_t v) { return v < 0 ? -v : v; }
inline int32_t abs32(int32_t v) { return v < 0 ? -v : v; }

static int detect_avx512f_uncached() {
#if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
    int info[4] = {0, 0, 0, 0};
    __cpuid(info, 0);
    if (info[0] < 7) return 0;
    __cpuid(info, 1);
    const bool osxsave = (info[2] & (1 << 27)) != 0;
    if (!osxsave) return 0;
    const unsigned long long xcr0 = _xgetbv(0);
    // Require XMM (bit 1), YMM (bit 2), opmask (bit 5), ZMM_Hi256 (bit 6), Hi16_ZMM (bit 7) => 0xE6.
    if ((xcr0 & 0xE6ULL) != 0xE6ULL) return 0;
    __cpuidex(info, 7, 0);
    return (info[1] & (1 << 16)) != 0 ? 1 : 0;
#elif (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__))
    unsigned int eax = 0, ebx = 0, ecx = 0, edx = 0;
    if (__get_cpuid_max(0, nullptr) < 7) return 0;
    if (!__get_cpuid(1, &eax, &ebx, &ecx, &edx)) return 0;
    if ((ecx & (1u << 27)) == 0) return 0;
    unsigned int xcr0_lo = 0, xcr0_hi = 0;
    __asm__ __volatile__("xgetbv" : "=a"(xcr0_lo), "=d"(xcr0_hi) : "c"(0));
    if ((xcr0_lo & 0xE6u) != 0xE6u) return 0;
    if (!__get_cpuid_count(7, 0, &eax, &ebx, &ecx, &edx)) return 0;
    return (ebx & (1u << 16)) != 0 ? 1 : 0;
#else
    return 0;
#endif
}

inline void mul_g64_impl(const int64_t v[8], int64_t out[8]) {
    const int64_t v0 = v[0], v1 = v[1], v2 = v[2], v3 = v[3];
    const int64_t v4 = v[4], v5 = v[5], v6 = v[6], v7 = v[7];
    out[0] = v0;
    out[1] = v0 + 2 * v2;
    out[2] = v0 + 2 * v4;
    out[3] = v0 + 2 * v6;
    out[4] = v0 + 4 * v1 + 2 * v2 + 2 * v3 + 2 * v4 + 2 * v5 + 2 * v6 + 2 * v7;
    out[5] = v0 + 2 * v3;
    out[6] = v0 + 2 * v5;
    out[7] = v0 + 2 * v7;
}

inline void mul_ginv4_64_impl(const int64_t x[8], int64_t out[8]) {
    const int64_t x0 = x[0], x1 = x[1], x2 = x[2], x3 = x[3];
    const int64_t x4 = x[4], x5 = x[5], x6 = x[6], x7 = x[7];
    out[0] = 4 * x0;
    out[1] = 5 * x0 - x1 - x2 - x3 + x4 - x5 - x6 - x7;
    out[2] = 2 * x1 - 2 * x0;
    out[3] = 2 * x5 - 2 * x0;
    out[4] = 2 * x2 - 2 * x0;
    out[5] = 2 * x6 - 2 * x0;
    out[6] = 2 * x3 - 2 * x0;
    out[7] = 2 * x7 - 2 * x0;
}

inline int32_t is_2e8_64_impl(const int64_t x[8]) {
    const int64_t p = floor_mod64(x[0], 2);
    int64_t s = x[0];
    for (int i = 1; i < 8; ++i) {
        if (floor_mod64(x[i], 2) != p) return 0;
        s += x[i];
    }
    return floor_mod64(s, 4) == 0 ? 1 : 0;
}

inline int64_t norm_sq8_64_impl(const int64_t x[8]) {
    int64_t acc = 0;
    for (int i = 0; i < 8; ++i) acc += x[i] * x[i];
    return acc;
}

inline int64_t dist_sq_scaled64_impl(int64_t scale, const int64_t y[8], const int64_t c[8]) {
    int64_t acc = 0;
    for (int i = 0; i < 8; ++i) {
        const int64_t d = y[i] - scale * c[i];
        acc += d * d;
    }
    return acc;
}

inline void decode_2d8_scaled64_impl(int64_t scale, const int64_t y[8], int64_t out[8]) {
    int64_t zs[8];
    int64_t sum_z = 0;
    const int64_t two_s = 2 * scale;
    for (int i = 0; i < 8; ++i) {
        zs[i] = floor_div64(y[i] + scale, two_s);
        sum_z += zs[i];
    }
    if (floor_mod64(sum_z, 2) != 0) {
        int best_idx = 0;
        int64_t best_res = abs64(y[0] - two_s * zs[0]);
        for (int i = 1; i < 8; ++i) {
            const int64_t r = abs64(y[i] - two_s * zs[i]);
            if (r > best_res) {
                best_res = r;
                best_idx = i;
            }
        }
        const int64_t yk = y[best_idx];
        const int64_t zk = zs[best_idx];
        zs[best_idx] = (yk >= two_s * zk) ? (zk + 1) : (zk - 1);
    }
    for (int i = 0; i < 8; ++i) out[i] = 2 * zs[i];
}

inline void decode_2e8_scaled64_impl(int64_t scale, const int64_t y[8], int64_t out[8]) {
    int64_t c0[8], c1[8], y_shift[8];
    decode_2d8_scaled64_impl(scale, y, c0);
    for (int i = 0; i < 8; ++i) y_shift[i] = y[i] - scale;
    decode_2d8_scaled64_impl(scale, y_shift, c1);
    for (int i = 0; i < 8; ++i) c1[i] += 1;
    const int64_t d0 = dist_sq_scaled64_impl(scale, y, c0);
    const int64_t d1 = dist_sq_scaled64_impl(scale, y, c1);
    if (d0 <= d1) {
        for (int i = 0; i < 8; ++i) out[i] = c0[i];
    } else {
        for (int i = 0; i < 8; ++i) out[i] = c1[i];
    }
}

inline void voronoi_decode64_impl(int64_t q, const int64_t code[8], int64_t out[8]) {
    int64_t xc[8], u[8];
    mul_g64_impl(code, xc);
    decode_2e8_scaled64_impl(q, xc, u);
    for (int i = 0; i < 8; ++i) out[i] = xc[i] - q * u[i];
}

// Fast 32-bit scalar Voronoi decode for fused GEMV baseline (exact for all q >= 2, |c| < q).
inline void decode_2d8_i32_scalar(int32_t q, const int32_t y[8], int32_t out[8]) {
    int32_t zs[8];
    int32_t sum_z = 0;
    const int32_t two_q = 2 * q;
    for (int i = 0; i < 8; ++i) {
        zs[i] = floor_div32(y[i] + q, two_q);
        sum_z += zs[i];
    }
    if ((sum_z & 1) != 0) {
        int best_idx = 0;
        int32_t best_res = abs32(y[0] - two_q * zs[0]);
        for (int i = 1; i < 8; ++i) {
            const int32_t r = abs32(y[i] - two_q * zs[i]);
            if (r > best_res) {
                best_res = r;
                best_idx = i;
            }
        }
        const int32_t yk = y[best_idx];
        const int32_t zk = zs[best_idx];
        zs[best_idx] = (yk >= two_q * zk) ? (zk + 1) : (zk - 1);
    }
    for (int i = 0; i < 8; ++i) out[i] = 2 * zs[i];
}

inline void voronoi_decode_i32_scalar(int32_t q, const int32_t code[8], int32_t rep[8]) {
    const int32_t c0 = code[0], c1 = code[1], c2 = code[2], c3 = code[3];
    const int32_t c4 = code[4], c5 = code[5], c6 = code[6], c7 = code[7];
    int32_t xc[8];
    xc[0] = c0;
    xc[1] = c0 + 2 * c2;
    xc[2] = c0 + 2 * c4;
    xc[3] = c0 + 2 * c6;
    xc[4] = c0 + 4 * c1 + 2 * (c2 + c3 + c4 + c5 + c6 + c7);
    xc[5] = c0 + 2 * c3;
    xc[6] = c0 + 2 * c5;
    xc[7] = c0 + 2 * c7;

    int32_t u0[8], u1[8], ys[8];
    decode_2d8_i32_scalar(q, xc, u0);
    for (int i = 0; i < 8; ++i) ys[i] = xc[i] - q;
    decode_2d8_i32_scalar(q, ys, u1);
    for (int i = 0; i < 8; ++i) u1[i] += 1;

    int64_t d0 = 0, d1 = 0;
    for (int i = 0; i < 8; ++i) {
        const int64_t e0 = static_cast<int64_t>(xc[i]) - static_cast<int64_t>(q) * u0[i];
        const int64_t e1 = static_cast<int64_t>(xc[i]) - static_cast<int64_t>(q) * u1[i];
        d0 += e0 * e0;
        d1 += e1 * e1;
    }
    const int32_t* u = (d0 <= d1) ? u0 : u1;
    for (int i = 0; i < 8; ++i) rep[i] = xc[i] - q * u[i];
}

inline int64_t sample_seg_cost64(int64_t i, int64_t j) {
    if (j <= i) return 0;
    const int64_t d = j - i;
    return d * d + 2 * d;
}

inline int64_t beta_dp64_impl(int64_t k, int64_t n) {
    std::vector<int64_t> dp(static_cast<size_t>(n + 1));
    for (int64_t j = 0; j <= n; ++j) dp[static_cast<size_t>(j)] = sample_seg_cost64(0, j);
    std::vector<int64_t> nxt(static_cast<size_t>(n + 1));
    for (int64_t step = 0; step < k; ++step) {
        for (int64_t j = 0; j <= n; ++j) {
            int64_t best = dp[0] + sample_seg_cost64(0, j);
            for (int64_t m = 1; m <= j; ++m) {
                const int64_t cand = dp[static_cast<size_t>(m)] + sample_seg_cost64(m, j);
                if (cand < best) best = cand;
            }
            nxt[static_cast<size_t>(j)] = best;
        }
        dp.swap(nxt);
    }
    return dp[static_cast<size_t>(n)];
}

#if defined(__AVX512F__)
// Exact 16-lane int32 floor_div(num, two_q) for |num| <= 10^6, two_q >= 2.
static inline __m512i avx512_exact_floor_div_pos(
    __m512i num, __m512i v_two_q, __m512 v_inv_two_q
) {
    const __m512 v_zero_i_f = _mm512_cvtepi32_ps(num);
    const __m512 v_quot_f = _mm512_floor_ps(_mm512_mul_ps(v_zero_i_f, v_inv_two_q));
    __m512i q_est = _mm512_cvttps_epi32(v_quot_f);
    const __m512i rem = _mm512_sub_epi32(num, _mm512_mullo_epi32(q_est, v_two_q));
    const __m512i v_zero = _mm512_setzero_si512();
    const __m512i v_one = _mm512_set1_epi32(1);
    const __mmask16 m_lt = _mm512_cmpgt_epi32_mask(v_zero, rem);
    const __mmask16 m_ge = _mm512_cmpge_epi32_mask(rem, v_two_q);
    q_est = _mm512_mask_sub_epi32(q_est, m_lt, q_est, v_one);
    q_est = _mm512_mask_add_epi32(q_est, m_ge, q_est, v_one);
    return q_est;
}

static inline void avx512_decode_2d8_16rows(
    const __m512i y[8],
    __m512i v_q,
    __m512i v_two_q,
    __m512 v_inv_two_q,
    __m512i out[8]
) {
    __m512i zs[8];
    __m512i sum_z = _mm512_setzero_si512();
    for (int i = 0; i < 8; ++i) {
        zs[i] = avx512_exact_floor_div_pos(_mm512_add_epi32(y[i], v_q), v_two_q, v_inv_two_q);
        sum_z = _mm512_add_epi32(sum_z, zs[i]);
    }
    const __m512i v_one = _mm512_set1_epi32(1);
    const __m512i v_zero = _mm512_setzero_si512();
    const __mmask16 odd_mask =
        _mm512_cmpneq_epi32_mask(_mm512_and_si512(sum_z, v_one), v_zero);

    if (odd_mask != 0) {
        __m512i best_idx = v_zero;
        __m512i best_res = _mm512_abs_epi32(_mm512_sub_epi32(y[0], _mm512_mullo_epi32(v_two_q, zs[0])));
        for (int i = 1; i < 8; ++i) {
            const __m512i r = _mm512_abs_epi32(_mm512_sub_epi32(y[i], _mm512_mullo_epi32(v_two_q, zs[i])));
            const __mmask16 gt = _mm512_cmpgt_epi32_mask(r, best_res);
            best_res = _mm512_mask_mov_epi32(best_res, gt, r);
            best_idx = _mm512_mask_mov_epi32(best_idx, gt, _mm512_set1_epi32(i));
        }
        const __m512i v_neg_one = _mm512_set1_epi32(-1);
        for (int i = 0; i < 8; ++i) {
            const __mmask16 hit =
                odd_mask & _mm512_cmpeq_epi32_mask(best_idx, _mm512_set1_epi32(i));
            if (hit != 0) {
                const __mmask16 ge = _mm512_cmpge_epi32_mask(y[i], _mm512_mullo_epi32(v_two_q, zs[i]));
                const __m512i delta = _mm512_mask_mov_epi32(v_neg_one, ge, v_one);
                zs[i] = _mm512_mask_add_epi32(zs[i], hit, zs[i], delta);
            }
        }
    }
    for (int i = 0; i < 8; ++i) {
        out[i] = _mm512_slli_epi32(zs[i], 1);
    }
}
#endif

}  // namespace

PNQ_API int32_t pnq_compiled_with_avx512f() {
#if defined(__AVX512F__)
    return 1;
#else
    return 0;
#endif
}

PNQ_API int32_t pnq_cpu_has_avx512f() {
    static const int cached = detect_avx512f_uncached();
    return static_cast<int32_t>(cached);
}

PNQ_API void pnq_mul_g64(const int64_t v[8], int64_t out[8]) { mul_g64_impl(v, out); }
PNQ_API void pnq_mul_ginv4_64(const int64_t x[8], int64_t out[8]) { mul_ginv4_64_impl(x, out); }
PNQ_API int32_t pnq_is_2e8_64(const int64_t x[8]) { return is_2e8_64_impl(x); }
PNQ_API int64_t pnq_norm_sq8_64(const int64_t x[8]) { return norm_sq8_64_impl(x); }
PNQ_API int64_t pnq_dist_sq_scaled64(int64_t scale, const int64_t y[8], const int64_t c[8]) {
    return dist_sq_scaled64_impl(scale, y, c);
}
PNQ_API void pnq_decode_2e8_scaled64(int64_t scale, const int64_t y[8], int64_t out[8]) {
    decode_2e8_scaled64_impl(scale, y, out);
}
PNQ_API void pnq_voronoi_encode64(int64_t q, const int64_t v[8], int64_t out[8]) {
    for (int i = 0; i < 8; ++i) out[i] = floor_mod64(v[i], q);
}
PNQ_API void pnq_voronoi_decode64(int64_t q, const int64_t code[8], int64_t out[8]) {
    voronoi_decode64_impl(q, code, out);
}

PNQ_API void pnq_qa_ldlq_schur64(
    int64_t h, int64_t j, int64_t w, int64_t u, int64_t out[5]
) {
    const int64_t qa = (h + j) * ((w - u) * (w - u) * h + u * u * j);
    const int64_t floor_val = w * w * h * j;
    const int64_t naive = (h + j) * (w * w * j);
    const int64_t bias = w * w * j * j;
    out[0] = qa;
    out[1] = floor_val;
    out[2] = naive;
    out[3] = bias;
    out[4] = (qa < naive) ? 1 : 0;
}

PNQ_API void pnq_beta_union_cost64(
    int64_t b1, int64_t b2, int64_t r, int64_t r_cov, int64_t ov_pen, int64_t out[3]
) {
    const int64_t c1 = b1 * b1 + (r > b1 * r_cov ? ov_pen : 0);
    const int64_t c2 = b2 * b2 + (r > b2 * r_cov ? ov_pen : 0);
    out[0] = c1;
    out[1] = c2;
    out[2] = (c1 <= c2) ? c1 : c2;
}

PNQ_API void pnq_beta_dp64(int64_t k, int64_t n, int64_t out[2]) {
    const int64_t cur = beta_dp64_impl(k, n);
    const int64_t nxt = beta_dp64_impl(k + 1, n);
    out[0] = cur;
    out[1] = (nxt <= cur) ? 1 : 0;
}

PNQ_API void pnq_polar_constr_d64(
    int64_t x, int64_t y, int64_t n_dim, int64_t k0, int64_t k1, int64_t out[4]
) {
    const int64_t s = x + y;
    out[0] = floor_mod64(s, 2);
    out[1] = floor_mod64(floor_div64(s, 2), 2);
    out[2] = floor_mod64(x, 2) * floor_mod64(y, 2);
    out[3] = 2 * n_dim - (k0 + k1);
}

PNQ_API void pnq_arikan_bhattacharyya64(int64_t z_num, int64_t z_den, int64_t out[6]) {
    const int64_t zp_num = z_num * z_num;
    const int64_t zp_den = z_den * z_den;
    const int64_t add_num = z_num * z_den + z_num * z_den;
    const int64_t add_den = z_den * z_den;
    const int64_t zm_num = add_num * zp_den - zp_num * add_den;
    const int64_t zm_den = add_den * zp_den;
    out[0] = zp_num;
    out[1] = zp_den;
    out[2] = zm_num;
    out[3] = zm_den;
    out[4] = (zp_num * z_den < z_num * zp_den) ? 1 : 0;
    out[5] = (zm_num < zm_den) ? 1 : 0;
}

PNQ_API void pnq_nsm_certificate64(int64_t g_num, int64_t g_den, int64_t out[3]) {
    const bool h_ok =
        (5855LL * 12960LL < 929LL * 100000LL) &&
        (929LL * 1000000LL < 76603LL * 12960LL) &&
        (76603LL * 76603LL * 28800LL < 169LL * 1000000LL * 1000000LL) &&
        (169LL * 1000000LL * 1000000LL < 76604LL * 76604LL * 28800LL) &&
        (76604LL * 12LL < 1000000LL);
    out[0] = h_ok ? 1 : 0;
    out[1] = (g_num * 12960LL < 929LL * g_den) ? 1 : 0;
    out[2] = (g_num * 12LL < g_den) ? 1 : 0;
}

// Honest scalar baseline for fused 2E_8 Voronoi dequantize-GEMV (exact IEEE-754, zero FMA).
PNQ_API void pnq_voronoi_dequant_gemv_scalar(
    const int32_t* codes,
    const float* scales,
    const float* x,
    float* out,
    int32_t m_rows,
    int32_t k_blocks,
    int32_t q
) {
#if defined(_MSC_VER)
#pragma loop(no_vector)
#endif
    for (int32_t r = 0; r < m_rows; ++r) {
        float acc = 0.0f;
        const int32_t row_blk_base = r * k_blocks;
        for (int32_t b = 0; b < k_blocks; ++b) {
            int32_t rep[8];
            voronoi_decode_i32_scalar(q, codes + static_cast<size_t>(row_blk_base + b) * 8, rep);
            const float sc = scales[row_blk_base + b];
            const float* xb = x + static_cast<size_t>(b) * 8;
            for (int k = 0; k < 8; ++k) {
                const float w = static_cast<float>(rep[k]) * sc;
                const float prod = w * xb[k];
                acc = acc + prod;
            }
        }
        out[r] = acc;
    }
}

// 16-row lockstep AVX-512F fused 2E_8 Voronoi dequantize-GEMV (zero FMA, 0-ULP parity with scalar).
// Cleanly falls back to scalar if compiled without __AVX512F__ or on non-AVX-512 CPUs.
PNQ_API int32_t pnq_voronoi_dequant_gemv_avx512(
    const int32_t* codes,
    const float* scales,
    const float* x,
    float* out,
    int32_t m_rows,
    int32_t k_blocks,
    int32_t q
) {
#if defined(__AVX512F__)
    if (!pnq_cpu_has_avx512f() || q < 2 || q > 2048) {
        pnq_voronoi_dequant_gemv_scalar(codes, scales, x, out, m_rows, k_blocks, q);
        return 0;
    }

    const __m512i v_q = _mm512_set1_epi32(q);
    const __m512i v_two_q = _mm512_set1_epi32(2 * q);
    const __m512 v_inv_two_q = _mm512_set1_ps(1.0f / static_cast<float>(2 * q));
    const __m512i v_one = _mm512_set1_epi32(1);

    // Row strides in int32 elements for 16-row gather (code stride = k_blocks * 8, scale stride = k_blocks).
    const int32_t code_row_stride = k_blocks * 8;
    const __m512i v_row_seq = _mm512_set_epi32(
        15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0
    );
    const __m512i v_code_row_off = _mm512_mullo_epi32(v_row_seq, _mm512_set1_epi32(code_row_stride));
    const __m512i v_scale_row_off = _mm512_mullo_epi32(v_row_seq, _mm512_set1_epi32(k_blocks));

    int32_t r = 0;
    for (; r + 16 <= m_rows; r += 16) {
        __m512 acc = _mm512_setzero_ps();
        const int32_t* row_codes_base = codes + static_cast<size_t>(r) * static_cast<size_t>(code_row_stride);
        const float* row_scales_base = scales + static_cast<size_t>(r) * static_cast<size_t>(k_blocks);

        for (int32_t b = 0; b < k_blocks; ++b) {
            const int32_t* blk_codes = row_codes_base + static_cast<size_t>(b) * 8;
            const __m512i c0 = _mm512_i32gather_epi32(v_code_row_off, blk_codes + 0, 4);
            const __m512i c1 = _mm512_i32gather_epi32(v_code_row_off, blk_codes + 1, 4);
            const __m512i c2 = _mm512_i32gather_epi32(v_code_row_off, blk_codes + 2, 4);
            const __m512i c3 = _mm512_i32gather_epi32(v_code_row_off, blk_codes + 3, 4);
            const __m512i c4 = _mm512_i32gather_epi32(v_code_row_off, blk_codes + 4, 4);
            const __m512i c5 = _mm512_i32gather_epi32(v_code_row_off, blk_codes + 5, 4);
            const __m512i c6 = _mm512_i32gather_epi32(v_code_row_off, blk_codes + 6, 4);
            const __m512i c7 = _mm512_i32gather_epi32(v_code_row_off, blk_codes + 7, 4);

            __m512i xc[8];
            xc[0] = c0;
            xc[1] = _mm512_add_epi32(c0, _mm512_slli_epi32(c2, 1));
            xc[2] = _mm512_add_epi32(c0, _mm512_slli_epi32(c4, 1));
            xc[3] = _mm512_add_epi32(c0, _mm512_slli_epi32(c6, 1));
            const __m512i s27 = _mm512_add_epi32(
                _mm512_add_epi32(_mm512_add_epi32(c2, c3), _mm512_add_epi32(c4, c5)),
                _mm512_add_epi32(c6, c7)
            );
            xc[4] = _mm512_add_epi32(
                _mm512_add_epi32(c0, _mm512_slli_epi32(c1, 2)),
                _mm512_slli_epi32(s27, 1)
            );
            xc[5] = _mm512_add_epi32(c0, _mm512_slli_epi32(c3, 1));
            xc[6] = _mm512_add_epi32(c0, _mm512_slli_epi32(c5, 1));
            xc[7] = _mm512_add_epi32(c0, _mm512_slli_epi32(c7, 1));

            __m512i u0[8], u1[8], ys[8];
            avx512_decode_2d8_16rows(xc, v_q, v_two_q, v_inv_two_q, u0);
            for (int k = 0; k < 8; ++k) ys[k] = _mm512_sub_epi32(xc[k], v_q);
            avx512_decode_2d8_16rows(ys, v_q, v_two_q, v_inv_two_q, u1);
            for (int k = 0; k < 8; ++k) u1[k] = _mm512_add_epi32(u1[k], v_one);

            __m512i e0[8], e1[8];
            __m512i d0 = _mm512_setzero_si512();
            __m512i d1 = _mm512_setzero_si512();
            for (int k = 0; k < 8; ++k) {
                e0[k] = _mm512_sub_epi32(xc[k], _mm512_mullo_epi32(v_q, u0[k]));
                e1[k] = _mm512_sub_epi32(xc[k], _mm512_mullo_epi32(v_q, u1[k]));
                d0 = _mm512_add_epi32(d0, _mm512_mullo_epi32(e0[k], e0[k]));
                d1 = _mm512_add_epi32(d1, _mm512_mullo_epi32(e1[k], e1[k]));
            }
            const __mmask16 use_c0 = _mm512_cmple_epi32_mask(d0, d1);
            const __m512 v_sc = _mm512_i32gather_ps(v_scale_row_off, row_scales_base + b, 4);
            const float* xb = x + static_cast<size_t>(b) * 8;

            for (int k = 0; k < 8; ++k) {
                const __m512i rep_k = _mm512_mask_mov_epi32(e1[k], use_c0, e0[k]);
                const __m512 w = _mm512_mul_ps(_mm512_cvtepi32_ps(rep_k), v_sc);
                const __m512 prod = _mm512_mul_ps(w, _mm512_set1_ps(xb[k]));
                acc = _mm512_add_ps(acc, prod);
            }
        }
        _mm512_storeu_ps(out + r, acc);
    }

    if (r < m_rows) {
        pnq_voronoi_dequant_gemv_scalar(
            codes + static_cast<size_t>(r) * static_cast<size_t>(code_row_stride),
            scales + static_cast<size_t>(r) * static_cast<size_t>(k_blocks),
            x,
            out + r,
            m_rows - r,
            k_blocks,
            q
        );
    }
    return 1;
#else
    pnq_voronoi_dequant_gemv_scalar(codes, scales, x, out, m_rows, k_blocks, q);
    return 0;
#endif
}

// SoA-packed 16-row AVX-512F fused 2E_8 Voronoi dequantize-GEMV (contiguous 64B vector loads,
// zero gather latency, 0-ULP bit-exact parity with scalar).
// `codes_soa` shape: (M/16, K_blocks, 8, 16) int32; `scales_soa` shape: (M/16, K_blocks, 16) float.
PNQ_API int32_t pnq_voronoi_dequant_gemv_avx512_soa(
    const int32_t* codes_soa,
    const float* scales_soa,
    const float* x,
    float* out,
    int32_t m_rows,
    int32_t k_blocks,
    int32_t q
) {
#if defined(__AVX512F__)
    if (!pnq_cpu_has_avx512f() || (m_rows % 16) != 0 || q < 2 || q > 2048) {
        return 0;
    }
    const __m512i v_q = _mm512_set1_epi32(q);
    const __m512i v_two_q = _mm512_set1_epi32(2 * q);
    const __m512 v_inv_two_q = _mm512_set1_ps(1.0f / static_cast<float>(2 * q));
    const __m512i v_one = _mm512_set1_epi32(1);

    const int32_t groups = m_rows / 16;
    for (int32_t g = 0; g < groups; ++g) {
        __m512 acc = _mm512_setzero_ps();
        const int32_t* g_codes = codes_soa + static_cast<size_t>(g) * static_cast<size_t>(k_blocks) * 128;
        const float* g_scales = scales_soa + static_cast<size_t>(g) * static_cast<size_t>(k_blocks) * 16;

        for (int32_t b = 0; b < k_blocks; ++b) {
            const int32_t* bc = g_codes + static_cast<size_t>(b) * 128;
            const __m512i c0 = _mm512_loadu_si512(bc + 0 * 16);
            const __m512i c1 = _mm512_loadu_si512(bc + 1 * 16);
            const __m512i c2 = _mm512_loadu_si512(bc + 2 * 16);
            const __m512i c3 = _mm512_loadu_si512(bc + 3 * 16);
            const __m512i c4 = _mm512_loadu_si512(bc + 4 * 16);
            const __m512i c5 = _mm512_loadu_si512(bc + 5 * 16);
            const __m512i c6 = _mm512_loadu_si512(bc + 6 * 16);
            const __m512i c7 = _mm512_loadu_si512(bc + 7 * 16);

            __m512i xc[8];
            xc[0] = c0;
            xc[1] = _mm512_add_epi32(c0, _mm512_slli_epi32(c2, 1));
            xc[2] = _mm512_add_epi32(c0, _mm512_slli_epi32(c4, 1));
            xc[3] = _mm512_add_epi32(c0, _mm512_slli_epi32(c6, 1));
            const __m512i s27 = _mm512_add_epi32(
                _mm512_add_epi32(_mm512_add_epi32(c2, c3), _mm512_add_epi32(c4, c5)),
                _mm512_add_epi32(c6, c7)
            );
            xc[4] = _mm512_add_epi32(
                _mm512_add_epi32(c0, _mm512_slli_epi32(c1, 2)),
                _mm512_slli_epi32(s27, 1)
            );
            xc[5] = _mm512_add_epi32(c0, _mm512_slli_epi32(c3, 1));
            xc[6] = _mm512_add_epi32(c0, _mm512_slli_epi32(c5, 1));
            xc[7] = _mm512_add_epi32(c0, _mm512_slli_epi32(c7, 1));

            __m512i u0[8], u1[8], ys[8];
            avx512_decode_2d8_16rows(xc, v_q, v_two_q, v_inv_two_q, u0);
            for (int k = 0; k < 8; ++k) ys[k] = _mm512_sub_epi32(xc[k], v_q);
            avx512_decode_2d8_16rows(ys, v_q, v_two_q, v_inv_two_q, u1);
            for (int k = 0; k < 8; ++k) u1[k] = _mm512_add_epi32(u1[k], v_one);

            __m512i e0[8], e1[8];
            __m512i d0 = _mm512_setzero_si512();
            __m512i d1 = _mm512_setzero_si512();
            for (int k = 0; k < 8; ++k) {
                e0[k] = _mm512_sub_epi32(xc[k], _mm512_mullo_epi32(v_q, u0[k]));
                e1[k] = _mm512_sub_epi32(xc[k], _mm512_mullo_epi32(v_q, u1[k]));
                d0 = _mm512_add_epi32(d0, _mm512_mullo_epi32(e0[k], e0[k]));
                d1 = _mm512_add_epi32(d1, _mm512_mullo_epi32(e1[k], e1[k]));
            }
            const __mmask16 use_c0 = _mm512_cmple_epi32_mask(d0, d1);
            const __m512 v_sc = _mm512_loadu_ps(g_scales + static_cast<size_t>(b) * 16);
            const float* xb = x + static_cast<size_t>(b) * 8;

            for (int k = 0; k < 8; ++k) {
                const __m512i rep_k = _mm512_mask_mov_epi32(e1[k], use_c0, e0[k]);
                const __m512 w = _mm512_mul_ps(_mm512_cvtepi32_ps(rep_k), v_sc);
                const __m512 prod = _mm512_mul_ps(w, _mm512_set1_ps(xb[k]));
                acc = _mm512_add_ps(acc, prod);
            }
        }
        _mm512_storeu_ps(out + static_cast<size_t>(g) * 16, acc);
    }
    return 1;
#else
    (void)codes_soa;
    (void)scales_soa;
    (void)x;
    (void)out;
    (void)m_rows;
    (void)k_blocks;
    (void)q;
    return 0;
#endif
}

#if defined(PNQ_BUILD_CLI)
int main() {
    // Built-in self-test verifying 2E_8 algebra, Conway-Sloane, Voronoi modulo, and GEMV parity.
    const int64_t v_odd[8] = {1, 0, -1, 1, 0, -1, 1, 0};
    int64_t x[8], rec4[8], code[8], vdec[8];
    pnq_mul_g64(v_odd, x);
    pnq_mul_ginv4_64(x, rec4);
    for (int i = 0; i < 8; ++i) {
        if (rec4[i] != 4 * v_odd[i]) {
            std::fprintf(stderr, "FAIL: G*(4*G^-1) mismatch at %d\n", i);
            return 1;
        }
    }
    if (!pnq_is_2e8_64(x) || pnq_norm_sq8_64(x) != 24) {
        std::fprintf(stderr, "FAIL: 2E_8 membership/norm check\n");
        return 1;
    }
    const int64_t v_ov[8] = {3, 2, 3, -2, 3, -3, 2, 1};
    pnq_voronoi_encode64(4, v_ov, code);
    pnq_voronoi_decode64(4, code, vdec);
    if (pnq_norm_sq8_64(vdec) != 40) {
        std::fprintf(stderr, "FAIL: voronoi_q4_overload norm\n");
        return 1;
    }

    // Fused GEMV bit-exact parity check (scalar vs AVX-512 / fallback)
    const int32_t m_rows = 64, k_blocks = 8, q = 8;
    std::vector<int32_t> codes(static_cast<size_t>(m_rows) * k_blocks * 8);
    std::vector<float> scales(static_cast<size_t>(m_rows) * k_blocks);
    std::vector<float> xv(static_cast<size_t>(k_blocks) * 8);
    uint32_t st = 20261221u;
    auto next_u32 = [&st]() -> uint32_t {
        st ^= st << 13;
        st ^= st >> 17;
        st ^= st << 5;
        return st;
    };
    for (size_t i = 0; i < codes.size(); ++i) codes[i] = static_cast<int32_t>(next_u32() % static_cast<uint32_t>(q));
    for (size_t i = 0; i < scales.size(); ++i) scales[i] = 0.05f + 0.25f * static_cast<float>(next_u32() & 255u) / 255.0f;
    for (size_t i = 0; i < xv.size(); ++i) xv[i] = -1.0f + 2.0f * static_cast<float>(next_u32() & 1023u) / 1023.0f;

    std::vector<float> out_scalar(static_cast<size_t>(m_rows), 0.0f);
    std::vector<float> out_simd(static_cast<size_t>(m_rows), 0.0f);
    pnq_voronoi_dequant_gemv_scalar(codes.data(), scales.data(), xv.data(), out_scalar.data(), m_rows, k_blocks, q);
    const int32_t used_avx = pnq_voronoi_dequant_gemv_avx512(
        codes.data(), scales.data(), xv.data(), out_simd.data(), m_rows, k_blocks, q
    );
    for (int32_t r = 0; r < m_rows; ++r) {
        uint32_t a = 0, b = 0;
        std::memcpy(&a, &out_scalar[static_cast<size_t>(r)], sizeof(float));
        std::memcpy(&b, &out_simd[static_cast<size_t>(r)], sizeof(float));
        if (a != b) {
            std::fprintf(stderr, "FAIL: GEMV bit-exact mismatch at row %d\n", r);
            return 1;
        }
    }
    std::printf(
        "{\"status\":\"PASS\",\"compiled_avx512f\":%d,\"cpu_avx512f\":%d,\"used_avx512f\":%d,\"gemv_bit_exact\":true}\n",
        pnq_compiled_with_avx512f(),
        pnq_cpu_has_avx512f(),
        used_avx
    );
    return 0;
}
#endif
