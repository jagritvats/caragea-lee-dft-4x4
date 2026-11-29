#!/usr/bin/env python3
"""Independent cross-check (NOT a certificate) of the 3x3 / 4x4 content spectra.

The certifier prove_4x4_all_sqfree.cpp computes contents with a hand-expanded
determinant and the normal-basis Mobius coordinate formula. This script uses
neither. For a subset S of Z/MZ it

  1. expands det F_M[S,S] by the Leibniz formula in the group ring
     Z[x]/(x^M - 1), so the result is an integer vector indexed by exponents
     e in Z/MZ;
  2. reduces it modulo the cyclotomic polynomial Phi_M(x), using exact
     python-flint polynomial remainders x^e mod Phi_M(x);
  3. takes the gcd of the resulting power-basis coefficients. The power basis
     {1, x, ..., x^(phi(M)-1)} is a Z-basis of Z[zeta_M], so this gcd is the
     largest integer n with Delta in n Z[zeta_M], i.e. the content c_M.

Coverage:
  M = 6, 30: every 3-subset and every 4-subset (no canonical-form reduction).
  M = 210:   every canonical {0,a,b,c} (the certifier's enumeration) plus a
             random sample of arbitrary 4-subsets and all canonical 3-subsets.
  M = 2310:  a random sample of canonical and of arbitrary 3- and 4-subsets;
             with --full-2310, every canonical {0,a,b} and {0,a,b,c} (about 7.4
             million sets, several minutes).
The script compares against the spectra in Table 1 of paper.tex and exits
nonzero on any discrepancy (any value outside the claimed set, any Sidon
4-set with content != 1, any zero determinant, or, for exhaustive moduli, a
claimed value that never occurs).
"""
import itertools
import math
import random
import sys
import time

import numpy as np
from flint import fmpz_poly

CLAIMED_C3 = {1, 2, 3}
CLAIMED_C4 = {
    6: {6, 12},
    30: {1, 2, 3, 4, 5, 6, 12},
    210: {1, 2, 3, 4, 5, 6, 7, 12},
    2310: {1, 2, 3, 4, 5, 6, 7, 12},
}
def perm_sign(p):
    s, seen = 1, [False] * len(p)
    for i in range(len(p)):
        if seen[i]:
            continue
        j, L = i, 0
        while not seen[j]:
            seen[j] = True
            j = p[j]
            L += 1
        if L % 2 == 0:
            s = -s
    return s


PERMS = {k: [(p, perm_sign(p)) for p in itertools.permutations(range(k))] for k in (3, 4)}


def reduction_matrix(M):
    """Row e = coefficients of x^e mod Phi_M(x) (exact, via FLINT)."""
    phi_poly = fmpz_poly.cyclotomic(M)
    deg = phi_poly.degree()
    R = np.zeros((M, deg), dtype=np.int64)
    for e in range(M):
        r = (fmpz_poly([0] * e + [1])) % phi_poly
        coeffs = [int(c) for c in r.coeffs()]
        assert len(coeffs) <= deg
        R[e, :len(coeffs)] = coeffs
    assert int(np.abs(R).max()) < 2**20
    return R


def content(S, M, R):
    k = len(S)
    exps, sgns = [], []
    for perm, sgn in PERMS[k]:
        exps.append(sum(S[i] * S[perm[i]] for i in range(k)) % M)
        sgns.append(sgn)
    # Leibniz expansion in Z[x]/(x^M-1), then reduction mod Phi_M via R
    coeffs = np.asarray(sgns, dtype=np.int64) @ R[exps]
    g = 0
    for c in coeffs.tolist():
        g = math.gcd(g, c)
    return g


def is_sidon(S, M):
    sums = [(S[i] + S[j]) % M for i in range(len(S)) for j in range(i, len(S))]
    return len(set(sums)) == len(sums)


def canonical_4sets(M):
    divs = [d for d in range(1, M) if M % d == 0]
    g = [math.gcd(x, M) for x in range(M)]
    for a in divs:
        for b in range(1, M):
            if b == a or g[b] < a:
                continue
            for c in range(b + 1, M):
                if c == a or g[c] < a:
                    continue
                yield (0, a, b, c)


class Spectrum:
    def __init__(self):
        self.c3, self.c4, self.c4_sidon, self.n3, self.n4 = set(), set(), set(), 0, 0
        self.errors = []

    def add(self, S, M, R):
        c = content(S, M, R)
        if c == 0:
            self.errors.append(f"zero determinant at M={M}, S={S}")
        if len(S) == 3:
            self.n3 += 1
            self.c3.add(c)
        else:
            self.n4 += 1
            self.c4.add(c)
            if is_sidon(S, M):
                self.c4_sidon.add(c)


def check(M, sp, exhaustive):
    ok = True
    claimed4 = CLAIMED_C4[M]
    print(f"  M={M}: {sp.n3} 3-sets, {sp.n4} 4-sets; c3={sorted(sp.c3)}; "
          f"c4={sorted(sp.c4)}; c4(Sidon)={sorted(sp.c4_sidon)}")
    for e in sp.errors:
        print("  DISCREPANCY:", e)
        ok = False
    if not sp.c3 <= CLAIMED_C3 or not sp.c4 <= claimed4:
        print(f"  DISCREPANCY: value outside claimed set (claimed c3={sorted(CLAIMED_C3)}, "
              f"c4={sorted(claimed4)})")
        ok = False
    if not sp.c4_sidon <= {1}:
        print("  DISCREPANCY: Sidon 4-set with content != 1")
        ok = False
    if exhaustive and (sp.c3 != CLAIMED_C3 or sp.c4 != claimed4):
        print("  DISCREPANCY: exhaustive spectrum differs from claimed spectrum")
        ok = False
    return ok


def main():
    rng = random.Random(20261129)
    ok = True
    t0 = time.time()
    for M in (6, 30):
        R = reduction_matrix(M)
        sp = Spectrum()
        for k in (3, 4):
            for S in itertools.combinations(range(M), k):
                sp.add(S, M, R)
        ok &= check(M, sp, exhaustive=True)

    M = 210
    R = reduction_matrix(M)
    sp = Spectrum()
    for a in range(1, M):
        for b in range(a + 1, M):
            sp.add((0, a, b), M, R)
    for S in canonical_4sets(M):
        sp.add(S, M, R)
    for _ in range(50000):
        sp.add(tuple(sorted(rng.sample(range(M), 4))), M, R)
    # all canonical triples are covered, so the spectrum must match exactly
    ok &= check(M, sp, exhaustive=True)

    M = 2310
    R = reduction_matrix(M)
    sp = Spectrum()
    divs = [d for d in range(1, M) if M % d == 0]
    g = [math.gcd(x, M) for x in range(M)]
    for _ in range(20000):
        sp.add(tuple(sorted(rng.sample(range(M), 3))), M, R)
    for _ in range(40000):
        sp.add(tuple(sorted(rng.sample(range(M), 4))), M, R)
    # canonical {0,a,b,c} sample: a | M, gcd(b,M) >= a, gcd(c,M) >= a, biased toward large a
    # (contents > 1 occur there)
    pools = {a: [x for x in range(1, M) if x != a and g[x] >= a] for a in divs}
    usable = [a for a in divs if len(pools[a]) >= 2]
    for _ in range(60000):
        a = rng.choice(usable)
        b, c = rng.sample(pools[a], 2)
        sp.add(tuple(sorted((0, a, b, c))), M, R)
    ok &= check(M, sp, exhaustive=False)
    if "--full-2310" in sys.argv:
        sp = Spectrum()
        for a in divs:
            for b in range(1, M):
                if b != a:
                    sp.add((0, a, b), M, R)
        for S in canonical_4sets(M):
            sp.add(S, M, R)
        print("  full canonical enumeration at M=2310:")
        ok &= check(M, sp, exhaustive=True)
    print(f"Elapsed {time.time() - t0:.1f}s")
    if not ok:
        print("CROSS-CHECK FAILED")
        return 1
    full = "exhaustively over canonical sets" if "--full-2310" in sys.argv else "sampled"
    print("CROSS-CHECK PASSED: all computed contents lie in the paper's spectra "
          f"(M=6,30,210 spectra reproduced exactly; M=2310 {full}).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
