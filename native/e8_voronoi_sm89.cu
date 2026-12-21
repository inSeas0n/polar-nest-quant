// PolarNestQuant v1.0.0 — Zero-Header CUDA NVRTC (sm_89) Silicon Engine
// Compiled at runtime via NVRTC 13.0 (--gpu-architecture=sm_89).
// Uses strict __fmul_rn / __fadd_rn (zero FMA contraction) for 0-ULP IEEE-754 parity
// with Lean 4.37.0, Python/NumPy, C++20 scalar, and C++20 AVX-512.

__device__ __forceinline__ long long floor_div64(long long a, long long b) {
    long long q = a / b;
    long long r = a % b;
    if (r != 0 && ((r < 0) != (b < 0))) {
        q -= 1;
    }
    return q;
}

__device__ __forceinline__ long long floor_mod64(long long a, long long b) {
    long long r = a % b;
    if (r != 0 && ((r < 0) != (b < 0))) {
        r += b;
    }
    return r;
}

__device__ __forceinline__ int floor_div32(int a, int b) {
    int q = a / b;
    int r = a % b;
    if (r != 0 && ((r < 0) != (b < 0))) {
        q -= 1;
    }
    return q;
}

__device__ __forceinline__ long long abs64(long long v) { return v < 0 ? -v : v; }
__device__ __forceinline__ int abs32(int v) { return v < 0 ? -v : v; }

__device__ __forceinline__ void mul_g64_dev(const long long v[8], long long out[8]) {
    long long v0 = v[0], v1 = v[1], v2 = v[2], v3 = v[3];
    long long v4 = v[4], v5 = v[5], v6 = v[6], v7 = v[7];
    out[0] = v0;
    out[1] = v0 + 2 * v2;
    out[2] = v0 + 2 * v4;
    out[3] = v0 + 2 * v6;
    out[4] = v0 + 4 * v1 + 2 * v2 + 2 * v3 + 2 * v4 + 2 * v5 + 2 * v6 + 2 * v7;
    out[5] = v0 + 2 * v3;
    out[6] = v0 + 2 * v5;
    out[7] = v0 + 2 * v7;
}

__device__ __forceinline__ void mul_ginv4_64_dev(const long long x[8], long long out[8]) {
    long long x0 = x[0], x1 = x[1], x2 = x[2], x3 = x[3];
    long long x4 = x[4], x5 = x[5], x6 = x[6], x7 = x[7];
    out[0] = 4 * x0;
    out[1] = 5 * x0 - x1 - x2 - x3 + x4 - x5 - x6 - x7;
    out[2] = 2 * x1 - 2 * x0;
    out[3] = 2 * x5 - 2 * x0;
    out[4] = 2 * x2 - 2 * x0;
    out[5] = 2 * x6 - 2 * x0;
    out[6] = 2 * x3 - 2 * x0;
    out[7] = 2 * x7 - 2 * x0;
}

__device__ __forceinline__ long long is_2e8_64_dev(const long long x[8]) {
    long long p = floor_mod64(x[0], 2);
    long long s = x[0];
    #pragma unroll
    for (int i = 1; i < 8; ++i) {
        if (floor_mod64(x[i], 2) != p) return 0;
        s += x[i];
    }
    return floor_mod64(s, 4) == 0 ? 1 : 0;
}

__device__ __forceinline__ long long norm_sq8_64_dev(const long long x[8]) {
    long long acc = 0;
    #pragma unroll
    for (int i = 0; i < 8; ++i) acc += x[i] * x[i];
    return acc;
}

__device__ __forceinline__ long long dist_sq_scaled64_dev(
    long long scale, const long long y[8], const long long c[8]
) {
    long long acc = 0;
    #pragma unroll
    for (int i = 0; i < 8; ++i) {
        long long d = y[i] - scale * c[i];
        acc += d * d;
    }
    return acc;
}

__device__ __forceinline__ void decode_2d8_scaled64_dev(
    long long scale, const long long y[8], long long out[8]
) {
    long long zs[8];
    long long sum_z = 0;
    long long two_s = 2 * scale;
    #pragma unroll
    for (int i = 0; i < 8; ++i) {
        zs[i] = floor_div64(y[i] + scale, two_s);
        sum_z += zs[i];
    }
    if (floor_mod64(sum_z, 2) != 0) {
        int best_idx = 0;
        long long best_res = abs64(y[0] - two_s * zs[0]);
        #pragma unroll
        for (int i = 1; i < 8; ++i) {
            long long r = abs64(y[i] - two_s * zs[i]);
            if (r > best_res) {
                best_res = r;
                best_idx = i;
            }
        }
        #pragma unroll
        for (int i = 0; i < 8; ++i) {
            if (i == best_idx) {
                zs[i] = (y[i] >= two_s * zs[i]) ? (zs[i] + 1) : (zs[i] - 1);
            }
        }
    }
    #pragma unroll
    for (int i = 0; i < 8; ++i) out[i] = 2 * zs[i];
}

__device__ __forceinline__ void decode_2e8_scaled64_dev(
    long long scale, const long long y[8], long long out[8]
) {
    long long c0[8], c1[8], y_shift[8];
    decode_2d8_scaled64_dev(scale, y, c0);
    #pragma unroll
    for (int i = 0; i < 8; ++i) y_shift[i] = y[i] - scale;
    decode_2d8_scaled64_dev(scale, y_shift, c1);
    #pragma unroll
    for (int i = 0; i < 8; ++i) c1[i] += 1;
    long long d0 = dist_sq_scaled64_dev(scale, y, c0);
    long long d1 = dist_sq_scaled64_dev(scale, y, c1);
    if (d0 <= d1) {
        #pragma unroll
        for (int i = 0; i < 8; ++i) out[i] = c0[i];
    } else {
        #pragma unroll
        for (int i = 0; i < 8; ++i) out[i] = c1[i];
    }
}

__device__ __forceinline__ long long sample_seg_cost_dev(long long i, long long j) {
    if (j <= i) return 0;
    long long d = j - i;
    return d * d + 2 * d;
}

__device__ __forceinline__ long long beta_dp_small_dev(long long k, long long n) {
    // n <= 16 for golden vectors (register-resident, zero local memory spill).
    long long dp[17];
    long long nxt[17];
    #pragma unroll
    for (int j = 0; j <= 16; ++j) {
        dp[j] = (j <= n) ? sample_seg_cost_dev(0, j) : 0;
    }
    for (long long step = 0; step < k; ++step) {
        for (int j = 0; j <= n; ++j) {
            long long best = dp[0] + sample_seg_cost_dev(0, j);
            for (int m = 1; m <= j; ++m) {
                long long cand = dp[m] + sample_seg_cost_dev(m, j);
                if (cand < best) best = cand;
            }
            nxt[j] = best;
        }
        for (int j = 0; j <= n; ++j) dp[j] = nxt[j];
    }
    return dp[n];
}

// Kernel 1: Batch evaluator for ALL 10 golden-vector families (stride = 16 int64 inputs, 20 int64 outputs).
// kind_id:
//   0: e8_basis_inverse      in[0..7]=v -> out[0..7]=x, out[8..15]=rec4, out[16]=is_2e8, out[17]=norm_sq
//   1: e8_membership_check   in[0..7]=x -> out[0]=is_2e8, out[1]=norm_sq
//   2: conway_sloane_decode  in[0]=scale, in[1..8]=y -> out[0..7]=dec, out[8]=dist_sq, out[9]=is_2e8, out[10]=idemp
//   3: voronoi_modulo        in[0]=q, in[1..8]=v -> out[0..7]=x, out[8..15]=code, out[16..23]=dec, out[24]=ov, out[25]=nsq
//   4: qa_ldlq_schur         in[0..3]=h,j,w,u -> out[0..4]=qa,floor,naive,bias,beats
//   5: beta_union_cost       in[0..4]=b1,b2,r,r_cov,ov_pen -> out[0..2]=c1,c2,best
//   6: beta_bellman_dp       in[0..1]=k,n -> out[0..1]=dp_cost,monotone_next
//   7: polar_constr_d        in[0..4]=x,y,n_dim,k0,k1 -> out[0..3]=sum_b0,sum_b1,carry,log2_det
//   8: arikan_bhattacharyya  in[0..1]=z_num,z_den -> out[0..5]=zp_n,zp_d,zm_n,zm_d,decay,lt1
//   9: nsm_certificate       in[0..1]=g_num,g_den -> out[0..2]=hier_ok,beats_e8,beats_z
extern "C" __global__ void pnq_sm89_eval_golden(
    const int* kinds,
    const long long* inputs,
    long long* outputs,
    int n_rows
) {
    int idx = blockIdx.x * blockDim.x + threadIdx.x;
    if (idx >= n_rows) return;
    int kind = kinds[idx];
    const long long* in = inputs + idx * 16;
    long long* out = outputs + idx * 28;

    if (kind == 0) {
        long long v[8], x[8], rec4[8];
        #pragma unroll
        for (int i = 0; i < 8; ++i) v[i] = in[i];
        mul_g64_dev(v, x);
        mul_ginv4_64_dev(x, rec4);
        #pragma unroll
        for (int i = 0; i < 8; ++i) {
            out[i] = x[i];
            out[8 + i] = rec4[i];
        }
        out[16] = is_2e8_64_dev(x);
        out[17] = norm_sq8_64_dev(x);
    } else if (kind == 1) {
        long long x[8];
        #pragma unroll
        for (int i = 0; i < 8; ++i) x[i] = in[i];
        out[0] = is_2e8_64_dev(x);
        out[1] = norm_sq8_64_dev(x);
    } else if (kind == 2) {
        long long scale = in[0];
        long long y[8], dec[8], dec2[8];
        #pragma unroll
        for (int i = 0; i < 8; ++i) y[i] = in[1 + i];
        decode_2e8_scaled64_dev(scale, y, dec);
        decode_2e8_scaled64_dev(1, dec, dec2);
        long long idemp = 1;
        #pragma unroll
        for (int i = 0; i < 8; ++i) {
            out[i] = dec[i];
            if (dec2[i] != dec[i]) idemp = 0;
        }
        out[8] = dist_sq_scaled64_dev(scale, y, dec);
        out[9] = is_2e8_64_dev(dec);
        out[10] = idemp;
    } else if (kind == 3) {
        long long q = in[0];
        long long v[8], x[8], code[8], xc[8], u[8], dec[8];
        #pragma unroll
        for (int i = 0; i < 8; ++i) {
            v[i] = in[1 + i];
            code[i] = floor_mod64(v[i], q);
        }
        mul_g64_dev(v, x);
        mul_g64_dev(code, xc);
        decode_2e8_scaled64_dev(q, xc, u);
        long long ov = 0;
        #pragma unroll
        for (int i = 0; i < 8; ++i) {
            dec[i] = xc[i] - q * u[i];
            out[i] = x[i];
            out[8 + i] = code[i];
            out[16 + i] = dec[i];
            if (dec[i] != x[i]) ov = 1;
        }
        out[24] = ov;
        out[25] = norm_sq8_64_dev(dec);
    } else if (kind == 4) {
        long long h = in[0], j = in[1], w = in[2], u = in[3];
        long long qa = (h + j) * ((w - u) * (w - u) * h + u * u * j);
        long long fl = w * w * h * j;
        long long na = (h + j) * (w * w * j);
        long long bi = w * w * j * j;
        out[0] = qa;
        out[1] = fl;
        out[2] = na;
        out[3] = bi;
        out[4] = (qa < na) ? 1 : 0;
    } else if (kind == 5) {
        long long b1 = in[0], b2 = in[1], r = in[2], rc = in[3], op = in[4];
        long long c1 = b1 * b1 + (r > b1 * rc ? op : 0);
        long long c2 = b2 * b2 + (r > b2 * rc ? op : 0);
        out[0] = c1;
        out[1] = c2;
        out[2] = (c1 <= c2) ? c1 : c2;
    } else if (kind == 6) {
        long long k = in[0], n = in[1];
        long long cur = beta_dp_small_dev(k, n);
        long long nxt = beta_dp_small_dev(k + 1, n);
        out[0] = cur;
        out[1] = (nxt <= cur) ? 1 : 0;
    } else if (kind == 7) {
        long long x = in[0], y = in[1], nd = in[2], k0 = in[3], k1 = in[4];
        long long s = x + y;
        out[0] = floor_mod64(s, 2);
        out[1] = floor_mod64(floor_div64(s, 2), 2);
        out[2] = floor_mod64(x, 2) * floor_mod64(y, 2);
        out[3] = 2 * nd - (k0 + k1);
    } else if (kind == 8) {
        long long zn = in[0], zd = in[1];
        long long zpn = zn * zn, zpd = zd * zd;
        long long an = zn * zd + zn * zd, ad = zd * zd;
        long long zmn = an * zpd - zpn * ad, zmd = ad * zpd;
        out[0] = zpn;
        out[1] = zpd;
        out[2] = zmn;
        out[3] = zmd;
        out[4] = (zpn * zd < zn * zpd) ? 1 : 0;
        out[5] = (zmn < zmd) ? 1 : 0;
    } else if (kind == 9) {
        long long gn = in[0], gd = in[1];
        int h_ok =
            (5855LL * 12960LL < 929LL * 100000LL) &&
            (929LL * 1000000LL < 76603LL * 12960LL) &&
            (76603LL * 76603LL * 28800LL < 169LL * 1000000LL * 1000000LL) &&
            (169LL * 1000000LL * 1000000LL < 76604LL * 76604LL * 28800LL) &&
            (76604LL * 12LL < 1000000LL);
        out[0] = h_ok ? 1 : 0;
        out[1] = (gn * 12960LL < 929LL * gd) ? 1 : 0;
        out[2] = (gn * 12LL < gd) ? 1 : 0;
    }
}

// Register-resident 2D_8 decoder (zero local memory spill — avoids dynamic indexing into arrays).
__device__ __forceinline__ void decode_2d8_i32_reg(
    int q,
    int y0, int y1, int y2, int y3, int y4, int y5, int y6, int y7,
    int& o0, int& o1, int& o2, int& o3, int& o4, int& o5, int& o6, int& o7
) {
    int two_q = 2 * q;
    int z0 = floor_div32(y0 + q, two_q);
    int z1 = floor_div32(y1 + q, two_q);
    int z2 = floor_div32(y2 + q, two_q);
    int z3 = floor_div32(y3 + q, two_q);
    int z4 = floor_div32(y4 + q, two_q);
    int z5 = floor_div32(y5 + q, two_q);
    int z6 = floor_div32(y6 + q, two_q);
    int z7 = floor_div32(y7 + q, two_q);

    int sum_z = z0 + z1 + z2 + z3 + z4 + z5 + z6 + z7;
    if ((sum_z & 1) != 0) {
        int r0 = abs32(y0 - two_q * z0);
        int r1 = abs32(y1 - two_q * z1);
        int r2 = abs32(y2 - two_q * z2);
        int r3 = abs32(y3 - two_q * z3);
        int r4 = abs32(y4 - two_q * z4);
        int r5 = abs32(y5 - two_q * z5);
        int r6 = abs32(y6 - two_q * z6);
        int r7 = abs32(y7 - two_q * z7);

        int bi = 0, br = r0;
        if (r1 > br) { br = r1; bi = 1; }
        if (r2 > br) { br = r2; bi = 2; }
        if (r3 > br) { br = r3; bi = 3; }
        if (r4 > br) { br = r4; bi = 4; }
        if (r5 > br) { br = r5; bi = 5; }
        if (r6 > br) { br = r6; bi = 6; }
        if (r7 > br) { br = r7; bi = 7; }

        if (bi == 0) z0 += (y0 >= two_q * z0) ? 1 : -1;
        else if (bi == 1) z1 += (y1 >= two_q * z1) ? 1 : -1;
        else if (bi == 2) z2 += (y2 >= two_q * z2) ? 1 : -1;
        else if (bi == 3) z3 += (y3 >= two_q * z3) ? 1 : -1;
        else if (bi == 4) z4 += (y4 >= two_q * z4) ? 1 : -1;
        else if (bi == 5) z5 += (y5 >= two_q * z5) ? 1 : -1;
        else if (bi == 6) z6 += (y6 >= two_q * z6) ? 1 : -1;
        else z7 += (y7 >= two_q * z7) ? 1 : -1;
    }
    o0 = 2 * z0; o1 = 2 * z1; o2 = 2 * z2; o3 = 2 * z3;
    o4 = 2 * z4; o5 = 2 * z5; o6 = 2 * z6; o7 = 2 * z7;
}

// Kernel 2: Fused 2E_8 Voronoi dequantize-GEMV on sm_89 (0 B local spill, 0-ULP IEEE-754 parity).
extern "C" __global__ void pnq_sm89_voronoi_dequant_gemv(
    const int* __restrict__ codes,
    const float* __restrict__ scales,
    const float* __restrict__ x,
    float* __restrict__ out,
    int m_rows,
    int k_blocks,
    int q
) {
    int r = blockIdx.x * blockDim.x + threadIdx.x;
    if (r >= m_rows) return;

    float acc = 0.0f;
    int row_blk_base = r * k_blocks;
    for (int b = 0; b < k_blocks; ++b) {
        int c_off = (row_blk_base + b) * 8;
        int c0 = codes[c_off + 0];
        int c1 = codes[c_off + 1];
        int c2 = codes[c_off + 2];
        int c3 = codes[c_off + 3];
        int c4 = codes[c_off + 4];
        int c5 = codes[c_off + 5];
        int c6 = codes[c_off + 6];
        int c7 = codes[c_off + 7];

        int x0 = c0;
        int x1 = c0 + 2 * c2;
        int x2 = c0 + 2 * c4;
        int x3 = c0 + 2 * c6;
        int x4 = c0 + 4 * c1 + 2 * (c2 + c3 + c4 + c5 + c6 + c7);
        int x5 = c0 + 2 * c3;
        int x6 = c0 + 2 * c5;
        int x7 = c0 + 2 * c7;

        int u00, u01, u02, u03, u04, u05, u06, u07;
        decode_2d8_i32_reg(q, x0, x1, x2, x3, x4, x5, x6, x7, u00, u01, u02, u03, u04, u05, u06, u07);

        int u10, u11, u12, u13, u14, u15, u16, u17;
        decode_2d8_i32_reg(
            q, x0 - q, x1 - q, x2 - q, x3 - q, x4 - q, x5 - q, x6 - q, x7 - q,
            u10, u11, u12, u13, u14, u15, u16, u17
        );
        u10 += 1; u11 += 1; u12 += 1; u13 += 1;
        u14 += 1; u15 += 1; u16 += 1; u17 += 1;

        int e00 = x0 - q * u00, e01 = x1 - q * u01, e02 = x2 - q * u02, e03 = x3 - q * u03;
        int e04 = x4 - q * u04, e05 = x5 - q * u05, e06 = x6 - q * u06, e07 = x7 - q * u07;
        int e10 = x0 - q * u10, e11 = x1 - q * u11, e12 = x2 - q * u12, e13 = x3 - q * u13;
        int e14 = x4 - q * u14, e15 = x5 - q * u15, e16 = x6 - q * u16, e17 = x7 - q * u17;

        long long d0 =
            (long long)e00 * e00 + (long long)e01 * e01 + (long long)e02 * e02 + (long long)e03 * e03 +
            (long long)e04 * e04 + (long long)e05 * e05 + (long long)e06 * e06 + (long long)e07 * e07;
        long long d1 =
            (long long)e10 * e10 + (long long)e11 * e11 + (long long)e12 * e12 + (long long)e13 * e13 +
            (long long)e14 * e14 + (long long)e15 * e15 + (long long)e16 * e16 + (long long)e17 * e17;

        int r0 = (d0 <= d1) ? e00 : e10;
        int r1 = (d0 <= d1) ? e01 : e11;
        int r2 = (d0 <= d1) ? e02 : e12;
        int r3 = (d0 <= d1) ? e03 : e13;
        int r4 = (d0 <= d1) ? e04 : e14;
        int r5 = (d0 <= d1) ? e05 : e15;
        int r6 = (d0 <= d1) ? e06 : e16;
        int r7 = (d0 <= d1) ? e07 : e17;

        float sc = scales[row_blk_base + b];
        int xb = b * 8;
        acc = __fadd_rn(acc, __fmul_rn(__fmul_rn((float)r0, sc), x[xb + 0]));
        acc = __fadd_rn(acc, __fmul_rn(__fmul_rn((float)r1, sc), x[xb + 1]));
        acc = __fadd_rn(acc, __fmul_rn(__fmul_rn((float)r2, sc), x[xb + 2]));
        acc = __fadd_rn(acc, __fmul_rn(__fmul_rn((float)r3, sc), x[xb + 3]));
        acc = __fadd_rn(acc, __fmul_rn(__fmul_rn((float)r4, sc), x[xb + 4]));
        acc = __fadd_rn(acc, __fmul_rn(__fmul_rn((float)r5, sc), x[xb + 5]));
        acc = __fadd_rn(acc, __fmul_rn(__fmul_rn((float)r6, sc), x[xb + 6]));
        acc = __fadd_rn(acc, __fmul_rn(__fmul_rn((float)r7, sc), x[xb + 7]));
    }
    out[r] = acc;
}
