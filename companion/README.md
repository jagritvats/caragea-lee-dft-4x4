# Companion note: non-Sidon 4×4 minors, Galois-splitting lifting, and explicit four-prime orders

This directory contains an earlier companion note on the Caragea–Lee conjecture, cited by the main manuscript (`../paper.tex`):

- **`paper.tex`**: *"Non-Sidon $4\times 4$ Principal Minors, Galois-Splitting Prime-Ideal Lifting, and Explicit Four-Prime Orders for the Caragea–Lee Conjecture"* (Jagrit Vats). It covers:
  1. nonvanishing of all non-Sidon $4\times 4$ principal minors (3-term arithmetic progressions, additive quadruples, antipodal pairs) for every square-free $N \ge 5$;
  2. the Galois-splitting index $s(m,p) = [G : \langle G^2, -1, p \rangle]$ and the families $N \in \{11p, 13p, 14p, 15p\}$ outside explicit finite lists of primes;
  3. a second-order $\mathfrak{P}$-adic analysis of $N = 110$;
  4. the first explicit $4$-prime orders $N = 1590 = 2 \cdot 3 \cdot 5 \cdot 53$ and $N = 3{,}000{,}002{,}430$, obtained as applications of the lifting theorem of Caragea–Lee–Malikiosis–Pfander (arXiv:2505.24326, Thm. 1.4) by exhaustive finite-field search. (Infinite families of $4$-prime orders with a very large fourth prime already follow from Thm. 1.5 of that paper.)
- **`CarageaLeeNonSidon.lean`**: Lean 4.36.0 file (core library only; no Mathlib, no `sorry`, no `native_decide`) checking the polynomial identities used in the note over an arbitrary commutative ring (3-term AP $4\times 4$ determinant expansion and unit-modulus identity, antipodal $4\times 4$ determinant identities) and the $N = 110$ anisotropic quadratic form over `Fin 11` and `Int`.

- **`code/`**: the programs behind the computational results of the note (listed below).

## Programs (`code/`)

All arithmetic is exact (integers and finite fields; no floating point). Each C++ program checks its claimed result with `CERT_CHECK` from `../../cert_check.hpp`, which `-DNDEBUG` does not disable, and exits with status 1 if a check fails. The Python audit raises an explicit error (exit status 1) on any failed check and does not rely on `assert`.

| Program | Result in `paper.tex` | Runtime (8 threads) | CI |
| :--- | :--- | :--- | :--- |
| `companion_audit.py` | Python/FLINT audit: Lemma 2.1 and Props. 2.4–2.6 (incl. all 520 parallelograms for $N \mid 30$), Thm. 3.1(2), Thm. 4.1 certificates and the $\mathcal{F}_{10}$ norm-bad primes $\{3,11,31\}$, Thm. 5.1(1)–(2), Burnside orbit counts, the moduli of Table 2 and all 31 witnesses of Table 3 | a few seconds | yes |
| `prove_4prime_exact.cpp` | $\mathcal{P}(3{,}000{,}002{,}430)$, $p = 100000081$ (Thm. 6.1(1), Table 2): $5{,}148{,}671$ orbits, orbit sum $614{,}429{,}641$ | about 5 s | yes |
| `prove_poly_orders.cpp` | $\mathcal{P}(N)$ for $N \in \{253, 286, 323, 391, 437\}$ (Thm. 6.1(3), Table 2) | about 4 s | yes |
| `prove_110_f22.cpp` | failure of the reverse lift $\mathcal{F}_{22}/\mathbb{F}_{5^5}$ for $N = 110$: 15 singular orbits out of $11{,}316$ for both factors (Thm. 5.1(3)) | under 1 s | yes |
| `prove_4prime_small.cpp` | $\mathcal{P}(1590)$ (Thm. 6.1(1), Table 2): $2{,}574{,}541$ orbits, orbit sum $614{,}429{,}641$ | about 2 min | no |
| `scan_30p_minimality.cpp` | minimality scan for $N = 30p$, $7 \le p \le 53$ (Thm. 6.1(2), Table 3) | about 4 min | no |

`prove_poly_orders.cpp` also runs $(m,p) = (21,11)$ and $(26,7)$, for which this lift does not apply (singular orbits exist); these are not used in the note. `prove_110_f22.cpp` also runs $\mathcal{F}_{21}/\mathbb{F}_{5^6}$ ($N = 105$), consistent with the obstruction at $N = 105$ in the main manuscript. Each program's header gives its method, expected output and build command.

The witness printed by `scan_30p_minimality.cpp` for a failing factor is the first singular subset found by any thread and can differ between runs; any such witness suffices. The 31 witnesses listed in `companion_audit.py` (and the representatives in Table 3) come from one run and are re-checked there independently.

### Running
```bash
cd companion/code
pip install -r ../../requirements.txt
python -B -W error companion_audit.py
for f in prove_4prime_exact prove_poly_orders prove_110_f22 prove_4prime_small scan_30p_minimality; do
  g++ -O2 -std=c++20 -fopenmp -Wall -Wextra -DNDEBUG "$f.cpp" -o "$f" && ./"$f" || exit 1
done
```
The CI workflow (`../.github/workflows/verify.yml`) runs the four fast programs on every push. The two slow programs (`prove_4prime_small`, `scan_30p_minimality`, about 6 min together on 8 threads, longer on a 4-core CI runner) are run by hand; set `OMP_NUM_THREADS` to limit the thread count. The runtimes in Table 2 of `paper.tex` were measured on 24 threads.

The main manuscript (`../paper.tex`) proves the full $4\times 4$ case (Sidon and non-Sidon sets) for all square-free $N$.
