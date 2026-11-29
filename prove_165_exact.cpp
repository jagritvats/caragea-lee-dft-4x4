#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

#include "cert_check.hpp"

// Exact O(1)-table finite field F_{5^10} (Q = 9,765,625 = 3125 * 3125)
// Exhaustive audit of all principal minors of F_33 over F_{5^10} (both omega and omega^{-1}),
// used for P_{<=14}(165) and P_{>=151}(165) (165 = 3 * 5 * 11). Exits nonzero unless the
// singular orbits are exactly those reported in the paper (none of size <= 14 for omega,
// none of size <= 12 for omega^{-1}).
struct F5_10 {
    static constexpr int P = 5;
    static constexpr int D = 10;
    static constexpr int Q = 9765625; // 5^10
    static constexpr int H = 3125;    // 5^5
    // Factor 0 of Phi_33(x) mod 5: x^10 + x^9 + 2*x^8 + x^7 + 4*x^6 + x^5 + 3*x^4 + 4*x^3 + 3*x + 1
    int mod_poly[11] = {1, 3, 0, 4, 3, 1, 4, 1, 2, 1, 1};
    vector<uint32_t> exp_tbl;
    vector<int32_t> log_tbl;
    uint16_t sub_half[H][H];

    int pack(const array<int, 10>& a) const {
        int v = 0, p5 = 1;
        for (int i = 0; i < 10; ++i) { v += a[i] * p5; p5 *= 5; }
        return v;
    }
    array<int, 10> unpack(int v) const {
        array<int, 10> a;
        for (int i = 0; i < 10; ++i) { a[i] = v % 5; v /= 5; }
        return a;
    }
    int mul_slow(int x, int y) const {
        auto a = unpack(x), b = unpack(y);
        int c[19] = {0};
        for (int i = 0; i < 10; ++i)
            if (a[i])
                for (int j = 0; j < 10; ++j)
                    c[i + j] += a[i] * b[j];
        for (int i = 18; i >= 10; --i) {
            int coef = c[i] % 5;
            if (coef) {
                for (int j = 0; j <= 10; ++j)
                    c[i - 10 + j] = (c[i - 10 + j] - coef * mod_poly[j]) % 5;
            }
        }
        array<int, 10> res;
        for (int i = 0; i < 10; ++i) {
            res[i] = c[i] % 5;
            if (res[i] < 0) res[i] += 5;
        }
        return pack(res);
    }
    int pow_slow(int base, long long e) const {
        int res = 1;
        while (e > 0) {
            if (e & 1) res = mul_slow(res, base);
            base = mul_slow(base, base);
            e >>= 1;
        }
        return res;
    }
    inline uint32_t sub(uint32_t x, uint32_t y) const {
        return (uint32_t)sub_half[x % H][y % H] + (uint32_t)H * sub_half[x / H][y / H];
    }
    inline uint32_t mul(uint32_t x, uint32_t y) const {
        if (x == 0 || y == 0) return 0;
        return exp_tbl[log_tbl[x] + log_tbl[y]];
    }
    inline uint32_t inv(uint32_t x) const {
        return exp_tbl[(Q - 1) - log_tbl[x]];
    }

    void init() {
        auto t0 = chrono::steady_clock::now();
        // 1. Build 5^5 x 5^5 subtraction table (19.5 MB)
        for (int x = 0; x < H; ++x) {
            int ax[5], vx = x;
            for (int i = 0; i < 5; ++i) { ax[i] = vx % 5; vx /= 5; }
            for (int y = 0; y < H; ++y) {
                int vy = y, res = 0, p5 = 1;
                for (int i = 0; i < 5; ++i) {
                    int ay = vy % 5; vy /= 5;
                    int d = ax[i] - ay;
                    if (d < 0) d += 5;
                    res += d * p5;
                    p5 *= 5;
                }
                sub_half[x][y] = (uint16_t)res;
            }
        }
        // 2. Find primitive root of F_{5^10}^* (Q - 1 = 9,765,624 = 2^3 * 3 * 11 * 71 * 521)
        int pf[5] = {2, 3, 11, 71, 521};
        int gen = -1;
        for (int cand = 2; cand < Q; ++cand) {
            // Also check cand^(Q-1) == 1 to verify irreducibility!
            if (pow_slow(cand, Q - 1) != 1) continue;
            bool ok = true;
            for (int f : pf) {
                if (pow_slow(cand, (Q - 1) / f) == 1) { ok = false; break; }
            }
            if (ok) { gen = cand; break; }
        }
        CERT_CHECK(gen != -1);

        // 3. Build log_tbl and exp_tbl in parallel via giant-step chunks!
        exp_tbl.resize(2 * (Q - 1));
        log_tbl.assign(Q, -1);
        const int NCHUNKS = 24;
        int chunk_sz = (Q - 1 + NCHUNKS - 1) / NCHUNKS;
        int g_chunk = pow_slow(gen, chunk_sz);
        vector<int> starts(NCHUNKS);
        starts[0] = 1;
        for (int c = 1; c < NCHUNKS; ++c) starts[c] = mul_slow(starts[c - 1], g_chunk);

        #pragma omp parallel for schedule(static, 1)
        for (int c = 0; c < NCHUNKS; ++c) {
            int start_idx = c * chunk_sz;
            int end_idx = min(Q - 1, start_idx + chunk_sz);
            int cur = starts[c];
            for (int i = start_idx; i < end_idx; ++i) {
                exp_tbl[i] = (uint32_t)cur;
                exp_tbl[i + (Q - 1)] = (uint32_t)cur;
                log_tbl[cur] = i;
                cur = mul_slow(cur, gen);
            }
        }
        // Verify completeness of multiplicative group (proves F_5[x]/(mod_poly) is a field, hence mod_poly is irreducible!)
        CERT_CHECK(log_tbl[0] == -1);
        for (int v = 1; v < Q; ++v) CERT_CHECK(log_tbl[v] >= 0 && log_tbl[v] < Q - 1);

        // 4. Verify w = x (packed = 5) has exact multiplicative order 33
        uint32_t w = 5;
        uint32_t pw = 1;
        for (int e = 1; e <= 33; ++e) {
            pw = mul(pw, w);
            if (e < 33) CERT_CHECK(pw != 1);
            else CERT_CHECK(pw == 1);
        }
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "F_{5^10} (size " << Q << ") initialized & field irreducibility certified in "
             << fixed << setprecision(2) << sec << "s! Exact order(x) = 33." << endl;
    }
};

static F5_10 F;
static constexpr int M = 33;
static const int UNITS33[20] = {
    1, 2, 4, 5, 7, 8, 10, 13, 14, 16,
    17, 19, 20, 23, 25, 26, 28, 29, 31, 32
};

// Fast bitmask scaling table for M = 33: split 33 bits into three 11-bit chunks (2048 entries each)!
static uint64_t scale_tbl[20][3][2048];

void init_scale_tbl() {
    // Verify all 20 units u in (Z/33Z)^* satisfy u^2 in <5> mod 33
    set<int> pow5;
    int cur = 1;
    for (int i = 0; i < 10; ++i) { pow5.insert(cur); cur = (cur * 5) % 33; }
    for (int u : UNITS33) {
        CERT_CHECK(pow5.count((u * u) % 33) == 1);
    }

    for (int ui = 0; ui < 20; ++ui) {
        int u = UNITS33[ui];
        for (int ch = 0; ch < 3; ++ch) {
            int base = ch * 11;
            for (int v = 0; v < 2048; ++v) {
                uint64_t out = 0;
                for (int b = 0; b < 11; ++b) {
                    if ((v >> b) & 1) {
                        int pos = ((base + b) * u) % M;
                        out |= (1ULL << pos);
                    }
                }
                scale_tbl[ui][ch][v] = out;
            }
        }
    }
}

inline uint64_t apply_scale33(uint64_t mask, int ui) {
    return scale_tbl[ui][0][mask & 2047ULL]
         | scale_tbl[ui][1][(mask >> 11) & 2047ULL]
         | scale_tbl[ui][2][(mask >> 22) & 2047ULL];
}

inline uint64_t rotr33(uint64_t mask, int s) {
    return ((mask >> s) | (mask << (33 - s))) & ((1ULL << 33) - 1ULL);
}

// Return orbit size in {mask : bit 0 set} * 33 / k (i.e. full orbit size in Z/33Z) if canonical, else 0!
inline int canonical_orbit_size_33(uint64_t mask) {
    // mask has bit 0 set
    int stab = 0;
    for (int ui = 0; ui < 20; ++ui) {
        uint64_t sm = (ui == 0 ? mask : apply_scale33(mask, ui));
        uint64_t tmp = sm;
        while (tmp) {
            int b = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            uint64_t cand = (b == 0 ? sm : rotr33(sm, b));
            if (cand < mask) return 0;
            if (cand == mask) stab++;
        }
    }
    return 660 / stab;
}

bool is_singular_33(uint64_t mask, const uint32_t pows[33]) {
    int idx[17], k = 0;
    uint64_t tmp = mask;
    while (tmp) {
        idx[k++] = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
    }
    uint32_t A[17][17];
    for (int i = 0; i < k; ++i) {
        int ii = idx[i];
        for (int j = 0; j < k; ++j)
            A[i][j] = pows[(ii * idx[j]) % 33];
    }
    for (int i = 0; i < k; ++i) {
        int piv = -1;
        for (int r = i; r < k; ++r) {
            if (A[r][i] != 0) { piv = r; break; }
        }
        if (piv == -1) return true;
        if (piv != i) {
            for (int c = i; c < k; ++c) swap(A[i][c], A[piv][c]);
        }
        uint32_t inv_p = F.inv(A[i][i]);
        for (int r = i + 1; r < k; ++r) {
            uint32_t ari = A[r][i];
            if (ari != 0) {
                uint32_t fac = F.mul(ari, inv_p);
                for (int c = i + 1; c < k; ++c) {
                    uint32_t aic = A[i][c];
                    if (aic != 0)
                        A[r][c] = F.sub(A[r][c], F.mul(fac, aic));
                }
            }
        }
    }
    return false;
}

int main() {
    F.init();
    init_scale_tbl();

    uint32_t pows0[33], pows1[33];
    uint32_t w0 = 5;
    uint32_t w1 = F.inv(w0);
    pows0[0] = 1; pows1[0] = 1;
    for (int i = 1; i < 33; ++i) {
        pows0[i] = F.mul(pows0[i - 1], w0);
        pows1[i] = F.mul(pows1[i - 1], w1);
    }

    auto t0 = chrono::steady_clock::now();
    long long total_orbits = 0;
    long long total_subsets = 0;
    long long zeros0 = 0, zeros1 = 0;

    // Enumerate all 2^32 masks with bit 0 set (4096 chunks of 2^20); keep the numerically
    // smallest mask of each AGL(1,33) orbit and weight it by its orbit size.
    long long zk0[34] = {0}, zk1[34] = {0};
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:total_orbits, total_subsets)
    for (int chunk = 0; chunk < 4096; ++chunk) {
        uint64_t start = ((uint64_t)chunk) << 20;
        uint64_t end = start + (1ULL << 20);
        for (uint64_t x = start; x < end; ++x) {
            int k = __builtin_popcountll(x) + 1;
            if (k < 2 || k > 16) continue;
            uint64_t mask = (x << 1) | 1ULL;
            int orb_sz = canonical_orbit_size_33(mask);
            if (orb_sz == 0) continue;
            total_orbits++;
            total_subsets += orb_sz;
            if (is_singular_33(mask, pows0)) {
                #pragma omp critical
                { zeros0++; zk0[k]++; cout << "  [w0 ZERO] k=" << k << " mask=" << mask << endl; }
            }
            if (is_singular_33(mask, pows1)) {
                #pragma omp critical
                { zeros1++; zk1[k]++; cout << "  [w1 ZERO] k=" << k << " mask=" << mask << endl; }
            }
        }
    }

    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    // Exact sum_{k=2}^{16} C(33, k) = (2^33 - 2 - 66) / 2 = 4,294,967,262
    const long long EXPECTED_SUBSETS = 4294967262LL;
    cout << "\n=== FULL EXACT RESULT FOR F_33 OVER F_{5^10} (N = 165 = 3*5*11) ===" << endl;
    cout << "Canonical AGL(1,33) orbits (2 <= k <= 16): " << total_orbits << endl;
    cout << "Total subsets covered: " << total_subsets << " (expected " << EXPECTED_SUBSETS << ")" << endl;
    cout << "Elapsed time: " << fixed << setprecision(2) << sec << "s" << endl;
    cout << "Singular orbits: z0 = " << zeros0 << ", z1 = " << zeros1 << endl;
    CERT_CHECK(total_subsets == EXPECTED_SUBSETS);
    CERT_CHECK(total_orbits == 6522552LL);
    // Singular orbits as reported in the paper: omega has 3 (sizes 15, 16 only),
    // omega^{-1} has 4 (sizes 13..16 only).
    CERT_CHECK(zeros0 == 3 && zeros1 == 4);
    for (int k = 2; k <= 14; ++k) CERT_CHECK(zk0[k] == 0);
    for (int k = 2; k <= 12; ++k) CERT_CHECK(zk1[k] == 0);
    // omega: no singular minor of size <= 14; by Jacobi complementarity (the complementary
    // minor of F_33(omega) lives in F_33(omega)^{-1} = F_33(omega^{-1})/33), and omega^{-1}
    // has no singular minor of size <= 12, F_33(omega) has none of size >= 21.
    cout << "Certificate: F_33(omega_0) over F_{5^10} has no singular principal minor of size\n"
         << "  1 <= k <= 14 or 21 <= k <= 33; this gives P_{<=14}(165) and P_{>=151}(165)." << endl;
    return 0;
}
