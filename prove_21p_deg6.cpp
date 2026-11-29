#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

#include "cert_check.hpp"

// Exhaustive check of all principal minors of F_21 over F_p[x]/(f) for degree-6 (and, for
// p = 37, degree-3) irreducible factors f of Phi_21 mod p, for both omega = x and omega^{-1}.
// Sizes 2..10 are enumerated over pure-translation orbits; sizes 11..21 follow by Jacobi
// complementarity from omega^{-1}. Exits nonzero unless every count matches the expected
// values below; z0 = z1 = 0 on one factor certifies P(21p) by the lifting theorem.

struct ModPoly {
    int p, d;
    vector<int> c; // c[0]..c[d], c[d] = 1
};

struct PolyElem {
    int c[6];
    bool is_zero(int d) const {
        for (int i = 0; i < d; ++i) if (c[i] != 0) return false;
        return true;
    }
};

inline PolyElem mul_poly(const PolyElem& a, const PolyElem& b, const ModPoly& mp) {
    int p = mp.p, d = mp.d;
    int tmp[11] = {0};
    for (int i = 0; i < d; ++i) {
        if (!a.c[i]) continue;
        for (int j = 0; j < d; ++j) tmp[i + j] += a.c[i] * b.c[j];
    }
    for (int i = 2 * d - 2; i >= d; --i) {
        int q = tmp[i] % p;
        if (q < 0) q += p;
        if (q) {
            for (int j = 0; j <= d; ++j) tmp[i - d + j] -= q * mp.c[j];
        }
    }
    PolyElem res = {{0,0,0,0,0,0}};
    for (int i = 0; i < d; ++i) {
        res.c[i] = tmp[i] % p;
        if (res.c[i] < 0) res.c[i] += p;
    }
    return res;
}

inline PolyElem sub_poly(const PolyElem& a, const PolyElem& b, int p, int d) {
    PolyElem res = {{0,0,0,0,0,0}};
    for (int i = 0; i < d; ++i) {
        int v = a.c[i] - b.c[i];
        if (v < 0) v += p;
        res.c[i] = v;
    }
    return res;
}

bool is_singular_21(uint32_t mask, const vector<PolyElem>& pows, const ModPoly& mp) {
    int idx[12], k = 0;
    uint32_t tmp = mask;
    while (tmp) {
        idx[k++] = __builtin_ctz(tmp);
        tmp &= tmp - 1;
    }
    PolyElem A[12][12];
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < k; ++j)
            A[i][j] = pows[(idx[i] * idx[j]) % 21];

    int p = mp.p, d = mp.d;
    for (int i = 0; i < k; ++i) {
        int piv = -1;
        for (int r = i; r < k; ++r) {
            if (!A[r][i].is_zero(d)) { piv = r; break; }
        }
        if (piv == -1) return true;
        if (piv != i) {
            for (int c = i; c < k; ++c) swap(A[i][c], A[piv][c]);
        }
        PolyElem piv_val = A[i][i];
        for (int r = i + 1; r < k; ++r) {
            if (!A[r][i].is_zero(d)) {
                PolyElem ari = A[r][i];
                for (int c = i + 1; c < k; ++c) {
                    PolyElem t1 = mul_poly(A[r][c], piv_val, mp);
                    PolyElem t2 = mul_poly(ari, A[i][c], mp);
                    A[r][c] = sub_poly(t1, t2, p, d);
                }
            }
        }
    }
    return false;
}

int main() {
    vector<uint32_t> trans_orbits;
    long long subset_sum = 0;
    for (uint32_t x = 1; x < (1u << 20); ++x) {
        int k = __builtin_popcount(x) + 1;
        if (k < 2 || k > 10) continue;
        uint32_t mask = (x << 1) | 1u;
        bool canon = true;
        int stab = 0;
        uint32_t tmp = mask;
        while (tmp) {
            int b = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            uint32_t rot = ((mask >> b) | (mask << (21 - b))) & ((1u << 21) - 1u);
            if (rot < mask) { canon = false; break; }
            if (rot == mask) stab++;
        }
        if (canon) {
            trans_orbits.push_back(mask);
            subset_sum += 21 / stab;
        }
    }
    CERT_CHECK(subset_sum == (1LL << 20) - 1 - 21);

    // Exact irreducible factors of Phi_21(x) mod p from FLINT:
    vector<pair<string, ModPoly>> tests = {
        {"N=231 (p=11, f0)", {11, 6, {1, 6, 10, 0, 10, 4, 1}}},
        {"N=231 (p=11, f1)", {11, 6, {1, 4, 10, 0, 10, 6, 1}}},
        {"N=357 (p=17, f0)", {17, 6, {1, 7, 12, 4, 12, 7, 1}}},
        {"N=357 (p=17, f1)", {17, 6, {1, 9, 10, 6, 10, 9, 1}}},
        {"N=399 (p=19, f0)", {19, 6, {1, 11, 7, 1, 11, 7, 1}}},
        {"N=399 (p=19, f1)", {19, 6, {1, 7, 11, 1, 7, 11, 1}}},
        {"N=483 (p=23, f0)", {23, 6, {1, 13, 22, 0, 22, 9, 1}}},
        {"N=483 (p=23, f1)", {23, 6, {1, 9, 22, 0, 22, 13, 1}}},
        {"N=651 (p=31, f0)", {31, 6, {1, 25, 5, 1, 25, 5, 1}}},
        {"N=651 (p=31, f1)", {31, 6, {1, 5, 25, 1, 5, 25, 1}}},
        {"N=777 (p=37, f1)", {37, 3, {36, 21, 14, 1}}},
        {"N=777 (p=37, f2)", {37, 3, {36, 23, 16, 1}}}
    };

    const map<string, pair<int, int>> expected = {
        {"N=231 (p=11, f0)", {9, 1}}, {"N=231 (p=11, f1)", {1, 9}},
        {"N=357 (p=17, f0)", {0, 0}}, {"N=357 (p=17, f1)", {0, 0}},
        {"N=399 (p=19, f0)", {4, 0}}, {"N=399 (p=19, f1)", {0, 4}},
        {"N=483 (p=23, f0)", {0, 0}}, {"N=483 (p=23, f1)", {0, 0}},
        {"N=651 (p=31, f0)", {0, 2}}, {"N=651 (p=31, f1)", {2, 0}},
        {"N=777 (p=37, f1)", {0, 0}}, {"N=777 (p=37, f2)", {0, 0}}};
    set<int> certified;
    for (auto& kv : tests) {
        string label = kv.first;
        ModPoly mp = kv.second;
        int p = mp.p;
        PolyElem x = {{0,1,0,0,0,0}};
        vector<PolyElem> pows0(21), pows1(21);
        pows0[0] = {{1,0,0,0,0,0}};
        for (int i = 1; i < 21; ++i) pows0[i] = mul_poly(pows0[i - 1], x, mp);
        PolyElem p21 = mul_poly(pows0[20], x, mp);
        CERT_CHECK(p21.c[0] == 1);
        for (int j = 1; j < mp.d; ++j) CERT_CHECK(p21.c[j] == 0);
        // Verify exact multiplicative order 21 (x^3 != 1 and x^7 != 1)
        auto is_one = [&](const PolyElem& e) {
            if (e.c[0] != 1) return false;
            for (int j = 1; j < mp.d; ++j) if (e.c[j] != 0) return false;
            return true;
        };
        CERT_CHECK(!is_one(pows0[3]) && !is_one(pows0[7]));
        pows1[0] = pows0[0];
        for (int i = 1; i < 21; ++i) pows1[i] = pows0[21 - i];

        int z0 = 0, z1 = 0;
        #pragma omp parallel for reduction(+:z0, z1)
        for (int i = 0; i < (int)trans_orbits.size(); ++i) {
            uint32_t mask = trans_orbits[i];
            if (is_singular_21(mask, pows0, mp)) z0++;
            if (is_singular_21(mask, pows1, mp)) z1++;
        }
        cout << setw(18) << label << ": z0=" << setw(3) << z0 << ", z1=" << setw(3) << z1;
        if (z0 == 0 && z1 == 0) cout << "  (no singular minor: certifies P(" << 21 * p << "))";
        cout << endl;
        CERT_CHECK(expected.count(label) == 1);
        CERT_CHECK(z0 == expected.at(label).first && z1 == expected.at(label).second);
        if (z0 == 0 && z1 == 0) certified.insert(21 * p);
    }
    CERT_CHECK(certified == (set<int>{357, 483, 777}));
    cout << "Certified (single prime ideal, all principal minors of F_21 nonzero): "
         << "P(357), P(483), P(777)." << endl;
    return 0;
}
