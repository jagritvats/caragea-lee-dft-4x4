/-
  CarageaLeeNonSidon.lean — Algebraic identities and the N=110 anisotropic form
  of paper.tex (Theorem 7.5(1)). Sections 2-3 below check 4x4 determinant identities for
  3-term-progression and antipodal 4-sets that are not needed in paper.tex (all 4x4
  principal minors are handled by its Theorem 4.2); they are kept for reference.

  Contains:
    1. Self-contained commutative ring (`CommRing R`) and a verified 3-variable
       polynomial normalizer (`Poly3`) with soundness proof over EVERY commutative ring `R`.
    2. **3-Term AP `4×4` Principal Minor (not used in paper.tex) over ANY `CommRing R`:**
         - Exact `4×4` determinant expansion `det4(F_N[{0,a,2a,c}]) = A(w) * v + B(u, w)`,
         - Exact cleared-denominator polynomial identity:
             `B(u,w)*B_rev(u,w) - A(w)*A_rev(u,w) = -(u-1)^2 (u-w)^4 (u-w^2)^2 (w-1)^2`,
         - Exact unit-modulus identity (modulo `u * ub = 1`, `w * wb = 1`):
             `B(u,w)*B(ub,wb) - A(w)*A(wb) = |u-1|^2 * |u-w|^4 * |u-w^2|^2 * |w-1|^2`,
         - Exact boundary vanishing identities `B(w^k, w) + w^(k^2) * A(w) = 0` for `k = 0, 1, 2`.
    3. **Antipodal Pair `S = {0, m, a, b}` (not used in paper.tex; the even-even case is the
       instance r = 1, s = 2 of Theorem 5.1(2) of paper.tex) over ANY `CommRing R`:**
         - Even-even case: `det4 = -2 * det3(F_{2m}[{0, a, b}])`,
         - Even-odd case: `det4 = 2 * ((u - 1) * (v - 1) + (t - 1)^2)`.
    4. **paper.tex Theorem 7.5(1) (`N = 110` Anisotropic Quadratic Form over `F_11`):**
         - Exact verification that `w = 2` is a primitive 10th root of unity mod `11`,
         - Exact verification that `v = (6, 4, 1)` lies in `ker(F_10(2)[B_3, B_3] mod 11)`,
         - Exact expansion `Q_{B_3}(0, x, y) ≡ 10x^2 + 9xy + 6y^2 (mod 11)` with `disc ≡ 6 (mod 11)`
           a quadratic non-residue mod `11`,
         - Kernel `decide` proof that `10x^2 + 9xy + 6y^2 ≡ 0 (mod 11) ↔ x ≡ y ≡ 0 (mod 11)`
           (both over `Fin 11` and universally over ALL `x, y : Int`).

  Zero `sorry`, zero `native_decide`, zero external dependencies (pure Lean 4 core), zero custom axioms.
-/

namespace CarageaLee

/-! ## 1. Self-Contained Commutative Ring Interface & 3-Variable Polynomial Reflection -/

/-- Minimal self-contained commutative ring typeclass (pure Lean 4 core). -/
class CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  mul_add : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section RingOps

variable {R : Type} [CommRing R]

def rZero : R := CommRing.zero
def rOne : R := CommRing.one
def rAdd (a b : R) : R := CommRing.add a b
def rNeg (a : R) : R := CommRing.neg a
def rSub (a b : R) : R := rAdd a (rNeg b)
def rMul (a b : R) : R := CommRing.mul a b

theorem r_add_assoc (a b c : R) : rAdd (rAdd a b) c = rAdd a (rAdd b c) := CommRing.add_assoc a b c
theorem r_add_comm (a b : R) : rAdd a b = rAdd b a := CommRing.add_comm a b
theorem r_zero_add (a : R) : rAdd rZero a = a := CommRing.zero_add a
theorem r_add_neg (a : R) : rAdd a (rNeg a) = rZero := CommRing.add_neg a
theorem r_mul_assoc (a b c : R) : rMul (rMul a b) c = rMul a (rMul b c) := CommRing.mul_assoc a b c
theorem r_mul_comm (a b : R) : rMul a b = rMul b a := CommRing.mul_comm a b
theorem r_one_mul (a : R) : rMul rOne a = a := CommRing.one_mul a
theorem r_mul_add (a b c : R) : rMul a (rAdd b c) = rAdd (rMul a b) (rMul a c) := CommRing.mul_add a b c

def rPow (a : R) : Nat → R
  | 0 => rOne
  | n + 1 => rMul (rPow a n) a

def rNat : Nat → R
  | 0 => rZero
  | n + 1 => rAdd (rNat n) rOne

def rInt : Int → R
  | Int.ofNat n => rNat n
  | Int.negSucc n => rNeg (rNat (n + 1))

theorem r_add_zero (a : R) : rAdd a rZero = a := by
  rw [r_add_comm, r_zero_add]

theorem r_mul_one (a : R) : rMul a rOne = a := by
  rw [r_mul_comm, r_one_mul]

theorem r_add_mul (a b c : R) : rMul (rAdd a b) c = rAdd (rMul a c) (rMul b c) := by
  rw [r_mul_comm, r_mul_add, r_mul_comm c a, r_mul_comm c b]

theorem r_neg_add (a : R) : rAdd (rNeg a) a = rZero := by
  rw [r_add_comm, r_add_neg]

theorem r_add_left_cancel (a b c : R) (h : rAdd a b = rAdd a c) : b = c := by
  have h1 : rAdd (rNeg a) (rAdd a b) = rAdd (rNeg a) (rAdd a c) := by rw [h]
  rw [← r_add_assoc, ← r_add_assoc, r_neg_add, r_zero_add, r_zero_add] at h1
  exact h1

theorem r_mul_zero (a : R) : rMul a rZero = rZero := by
  apply r_add_left_cancel (rMul a rZero)
  rw [← r_mul_add, r_zero_add, r_add_zero]

theorem r_zero_mul (a : R) : rMul rZero a = rZero := by
  rw [r_mul_comm]; exact r_mul_zero a

theorem r_neg_unique (a b : R) (h : rAdd a b = rZero) : b = rNeg a := by
  apply r_add_left_cancel a
  rw [h, r_add_neg]

theorem r_neg_zero : rNeg (rZero : R) = rZero := by
  symm; apply r_neg_unique; exact r_zero_add _

theorem r_neg_neg (a : R) : rNeg (rNeg a) = a := by
  symm; apply r_neg_unique; exact r_neg_add a

theorem r_neg_add_dist (a b : R) : rNeg (rAdd a b) = rAdd (rNeg a) (rNeg b) := by
  symm; apply r_neg_unique
  rw [r_add_assoc, ← r_add_assoc b (rNeg a),
      r_add_comm b (rNeg a), r_add_assoc (rNeg a),
      r_add_neg, r_add_zero, r_add_neg]

theorem r_mul_neg (a b : R) : rMul a (rNeg b) = rNeg (rMul a b) := by
  apply r_neg_unique
  rw [← r_mul_add, r_add_neg]
  exact r_mul_zero a

theorem r_neg_mul (a b : R) : rMul (rNeg a) b = rNeg (rMul a b) := by
  rw [r_mul_comm, r_mul_comm a b]; exact r_mul_neg b a

theorem r_neg_mul_neg (a b : R) : rMul (rNeg a) (rNeg b) = rMul a b := by
  rw [r_neg_mul, r_mul_neg, r_neg_neg]

theorem r_sub_mul (a b c : R) : rMul (rSub a b) c = rSub (rMul a c) (rMul b c) := by
  unfold rSub; rw [r_add_mul, r_neg_mul]

theorem r_mul_sub (a b c : R) : rMul a (rSub b c) = rSub (rMul a b) (rMul a c) := by
  unfold rSub; rw [r_mul_add, r_mul_neg]

theorem r_int_one : rInt (R := R) 1 = rOne := r_zero_add rOne

theorem r_int_neg_one : rInt (R := R) (-1) = rNeg rOne := by
  change rNeg (rAdd rZero rOne) = rNeg rOne
  rw [r_zero_add]

theorem r_int_neg (a : Int) : rInt (R := R) (-a) = rNeg (rInt a) := by
  cases a with
  | ofNat n =>
      cases n with
      | zero => exact r_neg_zero.symm
      | succ n => rfl
  | negSucc n =>
      change rInt (Int.ofNat (n + 1)) = rNeg (rNeg (rNat (n + 1)))
      exact (r_neg_neg _).symm

theorem r_int_add_ofNat (a : Int) (n : Nat) :
    rInt (R := R) (a + (n : Int)) = rAdd (rInt a) (rNat n) := by
  induction n with
  | zero => simp [rNat, r_add_zero]
  | succ n ih =>
      have h1 : a + ((n + 1 : Nat) : Int) = (a + (n : Int)) + 1 := by omega
      rw [h1]
      have hsucc : ∀ b : Int, rInt (R := R) (b + 1) = rAdd (rInt b) rOne := by
        intro b
        cases b with
        | ofNat k => rfl
        | negSucc k =>
            cases k with
            | zero =>
                change rZero = rAdd (rNeg (rAdd rZero rOne)) rOne
                rw [r_zero_add, r_neg_add]
            | succ k =>
                change rNeg (rNat (k + 1)) = rAdd (rNeg (rAdd (rNat (k + 1)) rOne)) rOne
                rw [r_neg_add_dist, r_add_assoc, r_neg_add, r_add_zero]
      rw [hsucc, ih]
      simp only [rNat]
      rw [r_add_assoc]

theorem r_int_add (a b : Int) : rInt (R := R) (a + b) = rAdd (rInt a) (rInt b) := by
  cases b with
  | ofNat n => exact r_int_add_ofNat a n
  | negSucc n =>
      have h1 : a + Int.negSucc n = -((-a) + ((n + 1 : Nat) : Int)) := by omega
      rw [h1, r_int_neg, r_int_add_ofNat, r_int_neg, r_neg_add_dist, r_neg_neg]
      rfl

theorem r_int_mul_nat (a : Int) (n : Nat) :
    rInt (R := R) (a * (n : Int)) = rMul (rInt a) (rNat n) := by
  induction n with
  | zero => simp [rNat, rInt, r_mul_zero]
  | succ n ih =>
      have h1 : a * ((n + 1 : Nat) : Int) = a * (n : Int) + a := by
        rw [Int.natCast_add, Int.mul_add]; simp
      rw [h1, r_int_add, ih]
      simp only [rNat]
      rw [r_mul_add, r_mul_one]

theorem r_int_mul (a b : Int) : rInt (R := R) (a * b) = rMul (rInt a) (rInt b) := by
  cases b with
  | ofNat n => exact r_int_mul_nat a n
  | negSucc n =>
      have h1 : a * Int.negSucc n = -(a * ((n + 1 : Nat) : Int)) := by
        change a * -((n + 1 : Nat) : Int) = _
        rw [Int.mul_neg]
      rw [h1, r_int_neg, r_int_mul_nat]
      change rNeg (rMul (rInt a) (rNat (n + 1))) = rMul (rInt a) (rNeg (rNat (n + 1)))
      exact (r_mul_neg _ _).symm

theorem r_pow_add (a : R) (m : Nat) : ∀ n, rPow a (m + n) = rMul (rPow a m) (rPow a n)
  | 0 => by simp [rPow, r_mul_one]
  | n + 1 => by
      have h : m + (n + 1) = (m + n) + 1 := by omega
      rw [h]
      simp only [rPow]
      rw [r_pow_add a m n, r_mul_assoc]

theorem r_mul_swap_left (a b c : R) : rMul a (rMul b c) = rMul b (rMul a c) := by
  rw [← r_mul_assoc, r_mul_comm a b, r_mul_assoc]

/-! ### 3-Variable Sorted Polynomial Normalizer (`Poly3`) -/

/-- Monomial `(e0, e1, e2, c)` representing `c * x^e0 * y^e1 * z^e2`. -/
abbrev Mon3 := Nat × Nat × Nat × Int

/-- Exponent key comparison (lexicographic). -/
def expCmp (a b : Nat × Nat × Nat) : Ordering :=
  match compare a.1 b.1 with
  | .eq =>
      match compare a.2.1 b.2.1 with
      | .eq => compare a.2.2 b.2.2
      | o => o
  | o => o

/-- Normalized 3-variable polynomial: strictly sorted list of nonzero-coeff monomials. -/
abbrev Poly3 := List Mon3

def evalMon3 (x y z : R) (m : Mon3) : R :=
  rMul (rInt m.2.2.2) (rMul (rPow x m.1) (rMul (rPow y m.2.1) (rPow z m.2.2.1)))

def evalPoly3 (x y z : R) : Poly3 → R
  | [] => rZero
  | m :: ms => rAdd (evalMon3 x y z m) (evalPoly3 x y z ms)

/-- Insert/merge a single monomial into a sorted polynomial, cancelling zeros. -/
def insertMon3 (m : Mon3) : Poly3 → Poly3
  | [] => if m.2.2.2 == 0 then [] else [m]
  | h :: t =>
      if m.2.2.2 == 0 then h :: t
      else
        match expCmp (m.1, m.2.1, m.2.2.1) (h.1, h.2.1, h.2.2.1) with
        | .lt => m :: h :: t
        | .gt => h :: insertMon3 m t
        | .eq =>
            let c := m.2.2.2 + h.2.2.2
            if c == 0 then t else (h.1, h.2.1, h.2.2.1, c) :: t

def p3Zero : Poly3 := []
def p3Const (c : Int) : Poly3 := if c == 0 then [] else [(0, 0, 0, c)]
def p3X : Poly3 := [(1, 0, 0, 1)]
def p3Y : Poly3 := [(0, 1, 0, 1)]
def p3Z : Poly3 := [(0, 0, 1, 1)]

def p3Add : Poly3 → Poly3 → Poly3
  | [], q => q
  | m :: ms, q => p3Add ms (insertMon3 m q)

def p3Neg : Poly3 → Poly3
  | [] => []
  | (e0, e1, e2, c) :: ms => (e0, e1, e2, -c) :: p3Neg ms

def p3Sub (p q : Poly3) : Poly3 := p3Add p (p3Neg q)

def mulMon3 (m : Mon3) (q : Poly3) : Poly3 :=
  q.foldl (fun acc n =>
    insertMon3 (m.1 + n.1, m.2.1 + n.2.1, m.2.2.1 + n.2.2.1, m.2.2.2 * n.2.2.2) acc) []

def p3Mul (p q : Poly3) : Poly3 :=
  p.foldl (fun acc m => p3Add (mulMon3 m q) acc) []

def p3Pow (p : Poly3) : Nat → Poly3
  | 0 => p3Const 1
  | n + 1 => p3Mul (p3Pow p n) p

theorem expCmp_eq_iff (a b : Nat × Nat × Nat) :
    expCmp a b = .eq → a = b := by
  rcases a with ⟨a1, a2, a3⟩
  rcases b with ⟨b1, b2, b3⟩
  unfold expCmp
  cases h1 : compare a1 b1 <;> simp
  · have e1 : a1 = b1 := Nat.compare_eq_eq.mp h1
    cases h2 : compare a2 b2 <;> simp
    · have e2 : a2 = b2 := Nat.compare_eq_eq.mp h2
      intro e3
      exact ⟨e1, e2, e3⟩

theorem evalPoly3_insertMon3 (x y z : R) (m : Mon3) :
    ∀ p : Poly3, evalPoly3 x y z (insertMon3 m p) = rAdd (evalMon3 x y z m) (evalPoly3 x y z p)
  | [] => by
      simp only [insertMon3]
      by_cases h0 : m.2.2.2 = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, evalPoly3, evalMon3]
        change rZero = rAdd (rMul rZero _) rZero
        rw [r_zero_mul, r_add_zero]
      · have hne : (m.2.2.2 == 0) = false := beq_false_of_ne h0
        simp [hne, evalPoly3]
  | h :: t => by
      simp only [insertMon3]
      by_cases h0 : m.2.2.2 = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, evalMon3]
        change evalPoly3 x y z (h :: t) = rAdd (rMul rZero _) (evalPoly3 x y z (h :: t))
        rw [r_zero_mul, r_zero_add]
      · have hne : (m.2.2.2 == 0) = false := beq_false_of_ne h0
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        cases hcmp : expCmp (m.1, m.2.1, m.2.2.1) (h.1, h.2.1, h.2.2.1) with
        | lt => rfl
        | gt =>
            simp only [evalPoly3, evalPoly3_insertMon3 x y z m t]
            rw [← r_add_assoc, r_add_comm (evalMon3 x y z h), r_add_assoc]
        | eq =>
            have heq := expCmp_eq_iff _ _ hcmp
            rcases m with ⟨m1, m2, m3, mc⟩
            rcases h with ⟨h1, h2, h3, hc⟩
            simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl, rfl⟩
            have hsum : rAdd (evalMon3 x y z (m1, m2, m3, mc)) (evalMon3 x y z (m1, m2, m3, hc)) =
                        evalMon3 x y z (m1, m2, m3, mc + hc) := by
              unfold evalMon3
              rw [r_int_add, r_add_mul]
            by_cases hc0 : mc + hc = 0
            · simp only [hc0, beq_self_eq_true, ↓reduceIte, evalPoly3]
              rw [← r_add_assoc, hsum, hc0]
              unfold evalMon3
              change evalPoly3 x y z t = rAdd (rMul rZero _) (evalPoly3 x y z t)
              rw [r_zero_mul, r_zero_add]
            · have hne2 : (mc + hc == 0) = false := beq_false_of_ne hc0
              simp only [hne2, Bool.false_eq_true, ↓reduceIte, evalPoly3]
              rw [← r_add_assoc, hsum]

theorem evalPoly3_add (x y z : R) :
    ∀ p q : Poly3, evalPoly3 x y z (p3Add p q) = rAdd (evalPoly3 x y z p) (evalPoly3 x y z q)
  | [], q => by simp [p3Add, evalPoly3, r_zero_add]
  | m :: ms, q => by
      simp only [p3Add, evalPoly3_add x y z ms, evalPoly3_insertMon3, evalPoly3]
      rw [← r_add_assoc, r_add_comm (evalPoly3 x y z ms), r_add_assoc]

theorem evalPoly3_neg (x y z : R) :
    ∀ p : Poly3, evalPoly3 x y z (p3Neg p) = rNeg (evalPoly3 x y z p)
  | [] => by simp [p3Neg, evalPoly3, r_neg_zero]
  | (e0, e1, e2, c) :: ms => by
      simp only [p3Neg, evalPoly3]
      rw [evalPoly3_neg x y z ms, r_neg_add_dist]
      congr 1
      unfold evalMon3
      rw [r_int_neg, r_neg_mul]

theorem evalPoly3_sub (x y z : R) (p q : Poly3) :
    evalPoly3 x y z (p3Sub p q) = rSub (evalPoly3 x y z p) (evalPoly3 x y z q) := by
  unfold p3Sub rSub
  rw [evalPoly3_add, evalPoly3_neg]

theorem evalMon3_mul (x y z : R) (m n : Mon3) :
    evalMon3 x y z (m.1 + n.1, m.2.1 + n.2.1, m.2.2.1 + n.2.2.1, m.2.2.2 * n.2.2.2) =
    rMul (evalMon3 x y z m) (evalMon3 x y z n) := by
  unfold evalMon3
  rw [r_int_mul, r_pow_add, r_pow_add, r_pow_add]
  repeat rw [r_mul_assoc]
  congr 1
  rw [r_mul_swap_left (rInt n.2.2.2) (rPow x m.1)]
  congr 1
  rw [r_mul_swap_left (rInt n.2.2.2) (rPow x n.1)]
  rw [r_mul_swap_left (rInt n.2.2.2) (rPow y m.2.1), r_mul_swap_left (rPow x n.1) (rPow y m.2.1)]
  congr 1
  rw [r_mul_swap_left (rInt n.2.2.2) (rPow y n.2.1)]
  rw [r_mul_swap_left (rInt n.2.2.2) (rPow z m.2.2.1),
      r_mul_swap_left (rPow y n.2.1) (rPow z m.2.2.1),
      r_mul_swap_left (rPow x n.1) (rPow z m.2.2.1)]
  congr 1
  rw [r_mul_swap_left (rPow y n.2.1) (rInt n.2.2.2), r_mul_swap_left (rPow x n.1) (rInt n.2.2.2)]

theorem evalPoly3_mulMon3_fold (x y z : R) (m : Mon3) :
    ∀ (q acc : Poly3),
      evalPoly3 x y z (q.foldl (fun acc n =>
        insertMon3 (m.1 + n.1, m.2.1 + n.2.1, m.2.2.1 + n.2.2.1, m.2.2.2 * n.2.2.2) acc) acc) =
      rAdd (rMul (evalMon3 x y z m) (evalPoly3 x y z q)) (evalPoly3 x y z acc)
  | [], acc => by
      simp only [List.foldl_nil, evalPoly3, r_mul_zero, r_zero_add]
  | n :: ns, acc => by
      simp only [List.foldl_cons, evalPoly3_mulMon3_fold x y z m ns,
                 evalPoly3_insertMon3, evalMon3_mul, evalPoly3]
      rw [r_mul_add, ← r_add_assoc,
          r_add_comm (rMul (evalMon3 x y z m) (evalPoly3 x y z ns)),
          r_add_assoc]

theorem evalPoly3_mulMon3 (x y z : R) (m : Mon3) (q : Poly3) :
    evalPoly3 x y z (mulMon3 m q) = rMul (evalMon3 x y z m) (evalPoly3 x y z q) := by
  unfold mulMon3
  rw [evalPoly3_mulMon3_fold]
  simp [evalPoly3, r_add_zero]

theorem evalPoly3_mul_fold (x y z : R) (q : Poly3) :
    ∀ (p acc : Poly3),
      evalPoly3 x y z (p.foldl (fun acc m => p3Add (mulMon3 m q) acc) acc) =
      rAdd (rMul (evalPoly3 x y z p) (evalPoly3 x y z q)) (evalPoly3 x y z acc)
  | [], acc => by
      simp only [List.foldl_nil, evalPoly3, r_zero_mul, r_zero_add]
  | m :: ms, acc => by
      simp only [List.foldl_cons, evalPoly3_mul_fold x y z q ms,
                 evalPoly3_add, evalPoly3_mulMon3, evalPoly3]
      rw [r_add_mul, ← r_add_assoc,
          r_add_comm (rMul (evalPoly3 x y z ms) (evalPoly3 x y z q)),
          r_add_assoc]

theorem evalPoly3_mul (x y z : R) (p q : Poly3) :
    evalPoly3 x y z (p3Mul p q) = rMul (evalPoly3 x y z p) (evalPoly3 x y z q) := by
  unfold p3Mul
  rw [evalPoly3_mul_fold]
  simp [evalPoly3, r_add_zero]

theorem evalPoly3_const (x y z : R) (c : Int) :
    evalPoly3 x y z (p3Const c) = rInt c := by
  unfold p3Const
  by_cases h0 : c = 0
  · subst h0; rfl
  · have hne : (c == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte, evalPoly3, evalMon3, rPow]
    rw [r_mul_one, r_mul_one, r_mul_one, r_add_zero]

theorem evalPoly3_pow (x y z : R) (p : Poly3) :
    ∀ n : Nat, evalPoly3 x y z (p3Pow p n) = rPow (evalPoly3 x y z p) n
  | 0 => by simp [p3Pow, rPow, evalPoly3_const, r_int_one]
  | n + 1 => by simp [p3Pow, rPow, evalPoly3_mul, evalPoly3_pow x y z p n]

theorem evalPoly3_X (x y z : R) : evalPoly3 x y z p3X = x := by
  simp only [p3X, evalPoly3, evalMon3, rPow, r_int_one]
  rw [r_add_zero, r_one_mul, r_one_mul, r_mul_one, r_mul_one]

theorem evalPoly3_Y (x y z : R) : evalPoly3 x y z p3Y = y := by
  simp only [p3Y, evalPoly3, evalMon3, rPow, r_int_one]
  rw [r_add_zero, r_one_mul, r_one_mul, r_one_mul, r_mul_one]

theorem evalPoly3_Z (x y z : R) : evalPoly3 x y z p3Z = z := by
  simp only [p3Z, evalPoly3, evalMon3, rPow, r_int_one]
  rw [r_add_zero, r_one_mul, r_one_mul, r_one_mul, r_one_mul]

/-- Exact `3×3` determinant over any `CommRing R`. -/
def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) : R :=
  rAdd (rMul a00 (rSub (rMul a11 a22) (rMul a12 a21)))
       (rSub (rMul a02 (rSub (rMul a10 a21) (rMul a11 a20)))
             (rMul a01 (rSub (rMul a10 a22) (rMul a12 a20))))

/-- Exact `4×4` Laplace expansion along row 0 over any `CommRing R`. -/
def det4
    (a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 : R) : R :=
  rSub (rAdd (rMul a00 (det3 a11 a12 a13 a21 a22 a23 a31 a32 a33))
             (rMul a02 (det3 a10 a11 a13 a20 a21 a23 a30 a31 a33)))
       (rAdd (rMul a01 (det3 a10 a12 a13 a20 a22 a23 a30 a32 a33))
             (rMul a03 (det3 a10 a11 a12 a20 a21 a22 a30 a31 a32)))

/-- Polynomial-level `3×3` and `4×4` determinants for reflection. -/
def p3Det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Poly3) : Poly3 :=
  p3Add (p3Mul a00 (p3Sub (p3Mul a11 a22) (p3Mul a12 a21)))
        (p3Sub (p3Mul a02 (p3Sub (p3Mul a10 a21) (p3Mul a11 a20)))
               (p3Mul a01 (p3Sub (p3Mul a10 a22) (p3Mul a12 a20))))

def p3Det4
    (a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 : Poly3) : Poly3 :=
  p3Sub (p3Add (p3Mul a00 (p3Det3 a11 a12 a13 a21 a22 a23 a31 a32 a33))
               (p3Mul a02 (p3Det3 a10 a11 a13 a20 a21 a23 a30 a31 a33)))
        (p3Add (p3Mul a01 (p3Det3 a10 a12 a13 a20 a22 a23 a30 a32 a33))
               (p3Mul a03 (p3Det3 a10 a11 a12 a20 a21 a22 a30 a31 a32)))

theorem evalPoly3_det3 (x y z : R) (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Poly3) :
    evalPoly3 x y z (p3Det3 a00 a01 a02 a10 a11 a12 a20 a21 a22) =
    det3 (evalPoly3 x y z a00) (evalPoly3 x y z a01) (evalPoly3 x y z a02)
         (evalPoly3 x y z a10) (evalPoly3 x y z a11) (evalPoly3 x y z a12)
         (evalPoly3 x y z a20) (evalPoly3 x y z a21) (evalPoly3 x y z a22) := by
  simp [p3Det3, det3, evalPoly3_add, evalPoly3_sub, evalPoly3_mul]

theorem evalPoly3_det4 (x y z : R)
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : Poly3) :
    evalPoly3 x y z (p3Det4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33) =
    det4 (evalPoly3 x y z a00) (evalPoly3 x y z a01) (evalPoly3 x y z a02) (evalPoly3 x y z a03)
         (evalPoly3 x y z a10) (evalPoly3 x y z a11) (evalPoly3 x y z a12) (evalPoly3 x y z a13)
         (evalPoly3 x y z a20) (evalPoly3 x y z a21) (evalPoly3 x y z a22) (evalPoly3 x y z a23)
         (evalPoly3 x y z a30) (evalPoly3 x y z a31) (evalPoly3 x y z a32) (evalPoly3 x y z a33) := by
  simp [p3Det4, det4, evalPoly3_add, evalPoly3_sub, evalPoly3_mul, evalPoly3_det3]

/-! ## 2. 3-Term AP Exact Identities Over Any `CommRing R` (not used in paper.tex) -/

/-- `A(w) = w (w - 1)^3 (w + 1)`. -/
def polyA (w : R) : R :=
  rMul w (rMul (rPow (rSub w rOne) 3) (rAdd w rOne))

/-- `B(u, w) = -(w - 1)(u^4 - 2u^3(w+1) + u^2(w^3+w^2+3w+1) - 2u(w^3+w^2) + w^4)`. -/
def polyB (u w : R) : R :=
  let c2 := rAdd (rPow w 3) (rAdd (rPow w 2) (rAdd (rMul (rInt 3) w) rOne))
  let inner :=
    rAdd (rSub (rAdd (rSub (rPow u 4)
                           (rMul (rInt 2) (rMul (rPow u 3) (rAdd w rOne))))
                     (rMul (rPow u 2) c2))
               (rMul (rInt 2) (rMul u (rAdd (rPow w 3) (rPow w 2)))))
         (rPow w 4)
  rMul (rNeg (rSub w rOne)) inner

/-- Reciprocal polynomial `A_rev(u, w) = u^4 * w^5 * A(w^{-1}) = -u^4 (w - 1)^3 (w + 1)`. -/
def polyA_rev (u w : R) : R :=
  rMul (rPow u 4) (rNeg (rMul (rPow (rSub w rOne) 3) (rAdd w rOne)))

/-- Reciprocal polynomial `B_rev(u, w) = u^4 * w^5 * B(u^{-1}, w^{-1})`. -/
def polyB_rev (u w : R) : R :=
  let c2 := rAdd rOne (rAdd w (rAdd (rMul (rInt 3) (rPow w 2)) (rPow w 3)))
  let inner :=
    rAdd (rSub (rAdd (rSub (rPow w 4)
                           (rMul (rInt 2) (rMul u (rMul (rPow w 3) (rAdd rOne w)))))
                     (rMul (rPow u 2) (rMul w c2)))
               (rMul (rInt 2) (rMul (rPow u 3) (rMul w (rAdd rOne w)))))
         (rPow u 4)
  rMul (rSub w rOne) inner

-- Polynomial ASTs for reflection (X = u, Y = w, Z = v)
private def pA : Poly3 :=
  p3Mul p3Y (p3Mul (p3Pow (p3Sub p3Y (p3Const 1)) 3) (p3Add p3Y (p3Const 1)))

private def pB : Poly3 :=
  let c2 := p3Add (p3Pow p3Y 3) (p3Add (p3Pow p3Y 2) (p3Add (p3Mul (p3Const 3) p3Y) (p3Const 1)))
  let inner :=
    p3Add (p3Sub (p3Add (p3Sub (p3Pow p3X 4)
                               (p3Mul (p3Const 2) (p3Mul (p3Pow p3X 3) (p3Add p3Y (p3Const 1)))))
                        (p3Mul (p3Pow p3X 2) c2))
                 (p3Mul (p3Const 2) (p3Mul p3X (p3Add (p3Pow p3Y 3) (p3Pow p3Y 2)))))
          (p3Pow p3Y 4)
  p3Mul (p3Neg (p3Sub p3Y (p3Const 1))) inner

private def pA_rev : Poly3 :=
  p3Mul (p3Pow p3X 4) (p3Neg (p3Mul (p3Pow (p3Sub p3Y (p3Const 1)) 3) (p3Add p3Y (p3Const 1))))

private def pB_rev : Poly3 :=
  let c2 := p3Add (p3Const 1) (p3Add p3Y (p3Add (p3Mul (p3Const 3) (p3Pow p3Y 2)) (p3Pow p3Y 3)))
  let inner :=
    p3Add (p3Sub (p3Add (p3Sub (p3Pow p3Y 4)
                               (p3Mul (p3Const 2) (p3Mul p3X (p3Mul (p3Pow p3Y 3) (p3Add (p3Const 1) p3Y)))))
                        (p3Mul (p3Pow p3X 2) (p3Mul p3Y c2)))
                 (p3Mul (p3Const 2) (p3Mul (p3Pow p3X 3) (p3Mul p3Y (p3Add (p3Const 1) p3Y)))))
          (p3Pow p3X 4)
  p3Mul (p3Sub p3Y (p3Const 1)) inner

private def p3AP_mat : Poly3 :=
  p3Det4
    (p3Const 1) (p3Const 1) (p3Const 1) (p3Const 1)
    (p3Const 1) p3Y         (p3Pow p3Y 2) p3X
    (p3Const 1) (p3Pow p3Y 2) (p3Pow p3Y 4) (p3Pow p3X 2)
    (p3Const 1) p3X         (p3Pow p3X 2) p3Z

private def pThm1_rhs : Poly3 :=
  p3Neg (p3Mul (p3Pow (p3Sub p3X (p3Const 1)) 2)
         (p3Mul (p3Pow (p3Sub p3X p3Y) 4)
          (p3Mul (p3Pow (p3Sub p3X (p3Pow p3Y 2)) 2)
                 (p3Pow (p3Sub p3Y (p3Const 1)) 2))))

private theorem p3AP_det_check : p3AP_mat = p3Add (p3Mul pA p3Z) pB := by decide
private theorem pThm1_poly_check : p3Sub (p3Mul pB pB_rev) (p3Mul pA pA_rev) = pThm1_rhs := by decide

private theorem eval_pA (u w v : R) : evalPoly3 u w v pA = polyA w := by
  simp only [pA, polyA, evalPoly3_mul, evalPoly3_pow, evalPoly3_sub, evalPoly3_add,
             evalPoly3_Y, evalPoly3_const, r_int_one]

private theorem eval_pB (u w v : R) : evalPoly3 u w v pB = polyB u w := by
  simp only [pB, polyB, evalPoly3_mul, evalPoly3_pow, evalPoly3_sub, evalPoly3_add,
             evalPoly3_neg, evalPoly3_X, evalPoly3_Y, evalPoly3_const, r_int_one]

private theorem eval_pA_rev (u w v : R) : evalPoly3 u w v pA_rev = polyA_rev u w := by
  simp only [pA_rev, polyA_rev, evalPoly3_mul, evalPoly3_pow, evalPoly3_sub, evalPoly3_add,
             evalPoly3_neg, evalPoly3_X, evalPoly3_Y, evalPoly3_const, r_int_one]

private theorem eval_pB_rev (u w v : R) : evalPoly3 u w v pB_rev = polyB_rev u w := by
  simp only [pB_rev, polyB_rev, evalPoly3_mul, evalPoly3_pow, evalPoly3_sub, evalPoly3_add,
             evalPoly3_X, evalPoly3_Y, evalPoly3_const, r_int_one]

/-- **3-Term AP Exact `4×4` Determinant Expansion (Every `CommRing R`):**
    `det F_N[{0, a, 2a, c}] = A(w) * v + B(u, w)`. -/
theorem thm1_det_expansion (u w v : R) :
    det4
      rOne rOne rOne rOne
      rOne w (rPow w 2) u
      rOne (rPow w 2) (rPow w 4) (rPow u 2)
      rOne u (rPow u 2) v
    = rAdd (rMul (polyA w) v) (polyB u w) := by
  have h := congrArg (evalPoly3 u w v) p3AP_det_check
  simp only [p3AP_mat, evalPoly3_det4, evalPoly3_add, evalPoly3_mul, evalPoly3_pow,
             evalPoly3_X, evalPoly3_Y, evalPoly3_Z, evalPoly3_const, r_int_one, eval_pA, eval_pB] at h
  exact h

/-- **3-Term AP Cleared-Denominator Polynomial Identity (Every `CommRing R`):**
    `B(u, w) * B_rev(u, w) - A(w) * A_rev(u, w) = -(u-1)^2 (u-w)^4 (u-w^2)^2 (w-1)^2`. -/
theorem thm1_poly_identity (u w : R) :
    rSub (rMul (polyB u w) (polyB_rev u w)) (rMul (polyA w) (polyA_rev u w)) =
    rNeg (rMul (rPow (rSub u rOne) 2)
          (rMul (rPow (rSub u w) 4)
           (rMul (rPow (rSub u (rPow w 2)) 2)
                 (rPow (rSub w rOne) 2)))) := by
  have h := congrArg (evalPoly3 u w rZero) pThm1_poly_check
  simp only [pThm1_rhs, evalPoly3_sub, evalPoly3_mul, evalPoly3_neg, evalPoly3_pow,
             evalPoly3_X, evalPoly3_Y, evalPoly3_const, r_int_one, eval_pA, eval_pB,
             eval_pA_rev, eval_pB_rev] at h
  exact h

-- Unit-modulus helper lemmas (`a * ab = 1`)
theorem rPow_mul_inv {a ab : R} (hab : rMul a ab = rOne) :
    ∀ n : Nat, rMul (rPow a n) (rPow ab n) = rOne
  | 0 => by simp [rPow, r_mul_one]
  | n + 1 => by
      simp only [rPow]
      rw [r_mul_assoc, ← r_mul_assoc a (rPow ab n),
          r_mul_comm a (rPow ab n), r_mul_assoc (rPow ab n),
          hab, r_mul_one]
      exact rPow_mul_inv hab n

/-- `rSub a b * rSub ab bb = - (rSub a b)^2 * ab * bb` when `a * ab = 1`, `b * bb = 1`. -/
theorem norm_sq_sub {a ab b bb : R} (ha : rMul a ab = rOne) (hb : rMul b bb = rOne) :
    rMul (rSub a b) (rSub ab bb) = rMul (rNeg (rPow (rSub a b) 2)) (rMul ab bb) := by
  have h1 : rMul (rSub a b) (rSub ab bb) =
            rAdd (rSub rOne (rMul a bb)) (rSub rOne (rMul b ab)) := by
    rw [r_sub_mul, r_mul_sub, r_mul_sub, ha, hb]
    unfold rSub
    rw [r_neg_add_dist, r_neg_neg, r_add_comm (rNeg (rMul b ab)) rOne]
  have h2 : rMul (rNeg (rPow (rSub a b) 2)) (rMul ab bb) =
            rAdd (rSub rOne (rMul a bb)) (rSub rOne (rMul b ab)) := by
    have hpow2 : rPow (rSub a b) 2 = rMul (rSub a b) (rSub a b) := by
      simp only [rPow, r_one_mul]
    rw [hpow2]
    have hsq : rMul (rSub a b) (rSub a b) =
               rAdd (rAdd (rMul a a) (rMul b b)) (rNeg (rAdd (rMul a b) (rMul a b))) := by
      rw [r_sub_mul, r_mul_sub, r_mul_sub]
      unfold rSub
      rw [r_neg_add_dist, r_neg_neg, r_mul_comm b a, r_neg_add_dist]
      rw [r_add_assoc, ← r_add_assoc (rNeg (rMul a b)),
          r_add_comm (rAdd (rNeg (rMul a b)) (rNeg (rMul a b))) (rMul b b),
          ← r_add_assoc (rMul a a)]
    rw [hsq, r_neg_add_dist, r_neg_neg, r_neg_add_dist, r_add_mul, r_add_mul, r_add_mul]
    have t1 : rMul (rNeg (rMul a a)) (rMul ab bb) = rNeg (rMul a bb) := by
      rw [r_neg_mul]; congr 1
      rw [r_mul_assoc, ← r_mul_assoc a ab bb, ha, r_one_mul]
    have t2 : rMul (rNeg (rMul b b)) (rMul ab bb) = rNeg (rMul b ab) := by
      rw [r_neg_mul]; congr 1
      rw [r_mul_assoc, r_mul_comm ab bb, ← r_mul_assoc b bb ab, hb, r_one_mul]
    have t3 : rMul (rMul a b) (rMul ab bb) = rOne := by
      rw [r_mul_assoc, ← r_mul_assoc b ab bb, r_mul_comm b ab,
          r_mul_assoc ab, hb, r_mul_one, ha]
    rw [t1, t2, t3]
    unfold rSub
    rw [r_add_comm (rAdd (rNeg (rMul a bb)) (rNeg (rMul b ab))),
        r_add_assoc, ← r_add_assoc rOne (rNeg (rMul a bb)),
        r_add_comm rOne (rNeg (rMul a bb)), r_add_assoc (rNeg (rMul a bb)),
        ← r_add_assoc, r_add_comm (rAdd rOne (rNeg (rMul a bb))),
        r_add_comm (rAdd rOne (rNeg (rMul b ab))), r_add_comm (rNeg (rMul a bb)) rOne]
  rw [h1, h2]

theorem polyA_rev_eq_unit {u ub w wb : R} (hu : rMul u ub = rOne) (hw : rMul w wb = rOne) :
    rMul (polyA_rev u w) (rMul (rPow ub 4) (rPow wb 5)) = polyA wb := by
  unfold polyA_rev polyA
  have hu4 : rMul (rPow u 4) (rPow ub 4) = rOne := rPow_mul_inv hu 4
  have hcancel : rMul (rMul (rPow u 4) (rNeg (rMul (rPow (rSub w rOne) 3) (rAdd w rOne))))
                      (rMul (rPow ub 4) (rPow wb 5)) =
                 rMul (rNeg (rMul (rPow (rSub w rOne) 3) (rAdd w rOne))) (rPow wb 5) := by
    rw [← r_mul_assoc, r_mul_assoc (rPow u 4),
        r_mul_comm _ (rPow ub 4), ← r_mul_assoc (rPow u 4),
        hu4, r_one_mul]
  rw [hcancel]
  have h1 : rMul (rNeg (rSub w rOne)) wb = rSub wb rOne := by
    rw [r_neg_mul, r_sub_mul, r_one_mul, hw]
    unfold rSub
    rw [r_neg_add_dist, r_neg_neg, r_add_comm]
  have h2 : rMul (rAdd w rOne) wb = rAdd wb rOne := by
    rw [r_add_mul, hw, r_one_mul, r_add_comm]
  have hwb5 : rPow wb 5 = rMul (rPow wb 3) (rMul wb wb) := by
    have ha := r_pow_add wb 3 2
    have hb : rPow wb 2 = rMul wb wb := by simp only [rPow, r_one_mul]
    rw [← hb]; exact ha
  have hsub3 : rMul (rNeg (rPow (rSub w rOne) 3)) (rPow wb 3) = rPow (rSub wb rOne) 3 := by
    have hl : rPow (rSub w rOne) 3 = rMul (rSub w rOne) (rMul (rSub w rOne) (rSub w rOne)) := by
      simp only [rPow, r_one_mul, r_mul_assoc]
    have hr : rPow wb 3 = rMul wb (rMul wb wb) := by
      simp only [rPow, r_one_mul, r_mul_assoc]
    have hres : rPow (rSub wb rOne) 3 = rMul (rSub wb rOne) (rMul (rSub wb rOne) (rSub wb rOne)) := by
      simp only [rPow, r_one_mul, r_mul_assoc]
    rw [hl, hr, hres, ← h1, r_neg_mul, r_neg_mul, r_neg_mul, r_neg_mul_neg]
    congr 1
    repeat rw [r_mul_assoc]
    congr 1
    rw [r_mul_swap_left (rSub w rOne) wb, r_mul_swap_left (rSub w rOne) wb]
    congr 1
    rw [r_mul_swap_left (rSub w rOne) wb]
  have hprod4 : ∀ (a b c d : R), rMul (rMul a b) (rMul c d) = rMul (rMul a c) (rMul b d) := by
    intro a b c d; rw [r_mul_assoc, r_mul_swap_left b c, ← r_mul_assoc]
  rw [hwb5, r_neg_mul, hprod4, ← r_neg_mul, ← r_neg_mul (rPow (rSub w rOne) 3), hsub3]
  rw [← r_mul_assoc (rAdd w rOne) wb wb, h2, r_mul_comm (rAdd wb rOne) wb,
      ← r_mul_assoc, r_mul_comm (rPow (rSub wb rOne) 3) wb, r_mul_assoc]

theorem polyB_rev_eq_unit {u ub w wb : R} (hu : rMul u ub = rOne) (hw : rMul w wb = rOne) :
    rMul (polyB_rev u w) (rMul (rPow ub 4) (rPow wb 5)) = polyB ub wb := by
  unfold polyB_rev polyB
  have hw1 : rMul (rSub w rOne) wb = rNeg (rSub wb rOne) := by
    rw [r_sub_mul, hw, r_one_mul]
    unfold rSub
    rw [r_neg_add_dist, r_neg_neg, r_add_comm]
  have hwb5 : rPow wb 5 = rMul wb (rPow wb 4) := by
    simp only [rPow]; rw [r_mul_comm _ wb]
  rw [hwb5]
  have hrearr :
      ∀ (a b c d e : R),
        rMul (rMul a b) (rMul c (rMul d e)) = rMul (rMul a d) (rMul b (rMul c e)) := by
    intro a b c d e
    repeat rw [r_mul_assoc]
    congr 1
    rw [r_mul_swap_left b c, r_mul_swap_left b d, r_mul_swap_left c d]
    congr 1
    rw [r_mul_swap_left c b]
  rw [hrearr, hw1]
  congr 1
  have hu2 : rMul (rPow u 2) (rPow ub 2) = rOne := rPow_mul_inv hu 2
  have hu3 : rMul (rPow u 3) (rPow ub 3) = rOne := rPow_mul_inv hu 3
  have hu4 : rMul (rPow u 4) (rPow ub 4) = rOne := rPow_mul_inv hu 4
  have hw2 : rMul (rPow w 2) (rPow wb 2) = rOne := rPow_mul_inv hw 2
  have hw3 : rMul (rPow w 3) (rPow wb 3) = rOne := rPow_mul_inv hw 3
  have hw4 : rMul (rPow w 4) (rPow wb 4) = rOne := rPow_mul_inv hw 4
  have u4_13 : rPow ub 4 = rMul ub (rPow ub 3) := by
    simp only [rPow]; rw [r_mul_comm _ ub]
  have u4_22 : rPow ub 4 = rMul (rPow ub 2) (rPow ub 2) := r_pow_add ub 2 2
  have u4_31 : rPow ub 4 = rMul (rPow ub 3) ub := rfl
  have w4_13 : rPow wb 4 = rMul wb (rPow wb 3) := by
    simp only [rPow]; rw [r_mul_comm _ wb]
  have w4_31 : rPow wb 4 = rMul (rPow wb 3) wb := rfl
  have w3_12 : rPow wb 3 = rMul wb (rPow wb 2) := by
    simp only [rPow]; rw [r_mul_comm _ wb]
  have w3_21 : rPow wb 3 = rMul (rPow wb 2) wb := rfl
  have hprod4 : ∀ (a b c d : R), rMul (rMul a b) (rMul c d) = rMul (rMul a c) (rMul b d) := by
    intro a b c d
    rw [r_mul_assoc, r_mul_swap_left b c, ← r_mul_assoc]
  have T1 : rMul (rPow w 4) (rMul (rPow ub 4) (rPow wb 4)) = rPow ub 4 := by
    rw [r_mul_comm (rPow ub 4), ← r_mul_assoc, hw4, r_one_mul]
  have T5 : rMul (rPow u 4) (rMul (rPow ub 4) (rPow wb 4)) = rPow wb 4 := by
    rw [← r_mul_assoc, hu4, r_one_mul]
  have T2 : rMul (rMul (rInt 2) (rMul u (rMul (rPow w 3) (rAdd rOne w))))
                 (rMul (rPow ub 4) (rPow wb 4)) =
            rMul (rInt 2) (rMul (rPow ub 3) (rAdd wb rOne)) := by
    have huu : rMul u (rPow ub 4) = rPow ub 3 := by
      rw [u4_13, ← r_mul_assoc, hu, r_one_mul]
    have hww : rMul (rMul (rPow w 3) (rAdd rOne w)) (rPow wb 4) = rAdd wb rOne := by
      rw [w4_31, hprod4, hw3, r_one_mul, r_add_mul, r_one_mul, hw]
    rw [r_mul_assoc, hprod4, huu, hww]
  have T4 : rMul (rMul (rInt 2) (rMul (rPow u 3) (rMul w (rAdd rOne w))))
                 (rMul (rPow ub 4) (rPow wb 4)) =
            rMul (rInt 2) (rMul ub (rAdd (rPow wb 3) (rPow wb 2))) := by
    have huu : rMul (rPow u 3) (rPow ub 4) = ub := by
      rw [u4_31, ← r_mul_assoc, hu3, r_one_mul]
    have hww : rMul (rMul w (rAdd rOne w)) (rPow wb 4) = rAdd (rPow wb 3) (rPow wb 2) := by
      rw [w4_13, hprod4, hw, r_one_mul, r_add_mul, r_one_mul]
      congr 1
      rw [w3_12, ← r_mul_assoc, hw, r_one_mul]
    rw [r_mul_assoc, hprod4, huu, hww]
  have T3 : rMul (rMul (rPow u 2) (rMul w (rAdd rOne (rAdd w (rAdd (rMul (rInt 3) (rPow w 2)) (rPow w 3))))))
                 (rMul (rPow ub 4) (rPow wb 4)) =
            rMul (rPow ub 2) (rAdd (rPow wb 3) (rAdd (rPow wb 2) (rAdd (rMul (rInt 3) wb) rOne))) := by
    have huu : rMul (rPow u 2) (rPow ub 4) = rPow ub 2 := by
      rw [u4_22, ← r_mul_assoc, hu2, r_one_mul]
    have hww : rMul (rMul w (rAdd rOne (rAdd w (rAdd (rMul (rInt 3) (rPow w 2)) (rPow w 3))))) (rPow wb 4) =
               rAdd (rPow wb 3) (rAdd (rPow wb 2) (rAdd (rMul (rInt 3) wb) rOne)) := by
      rw [w4_13, hprod4, hw, r_one_mul, r_add_mul, r_add_mul, r_add_mul, r_one_mul]
      have a1 : rMul w (rPow wb 3) = rPow wb 2 := by
        rw [w3_12, ← r_mul_assoc, hw, r_one_mul]
      have a2 : rMul (rMul (rInt 3) (rPow w 2)) (rPow wb 3) = rMul (rInt 3) wb := by
        rw [w3_21, r_mul_assoc, ← r_mul_assoc (rPow w 2), hw2, r_one_mul]
      rw [a1, a2, hw3]
    rw [hprod4, huu, hww]
  rw [r_add_mul, r_sub_mul, r_add_mul, r_sub_mul, T1, T2, T3, T4, T5]

/-- **3-Term AP Unit-Modulus Identity (Every `CommRing R` with `u*ub = 1`, `w*wb = 1`):**
    `|B|^2 - |A|^2 = |u - 1|^2 * |u - w|^4 * |u - w^2|^2 * |w - 1|^2`. -/
theorem thm1_unit_modulus_identity (u ub w wb : R)
    (hu : rMul u ub = rOne) (hw : rMul w wb = rOne) :
    rSub (rMul (polyB u w) (polyB ub wb)) (rMul (polyA w) (polyA wb)) =
    rMul (rMul (rSub u rOne) (rSub ub rOne))
         (rMul (rPow (rMul (rSub u w) (rSub ub wb)) 2)
               (rMul (rMul (rSub u (rPow w 2)) (rSub ub (rPow wb 2)))
                     (rMul (rSub w rOne) (rSub wb rOne)))) := by
  have hpoly := congrArg (fun t => rMul t (rMul (rPow ub 4) (rPow wb 5))) (thm1_poly_identity u w)
  have hlhs : rMul (rSub (rMul (polyB u w) (polyB_rev u w)) (rMul (polyA w) (polyA_rev u w)))
                   (rMul (rPow ub 4) (rPow wb 5)) =
              rSub (rMul (polyB u w) (polyB ub wb)) (rMul (polyA w) (polyA wb)) := by
    rw [r_sub_mul]
    congr 1
    · rw [r_mul_assoc, polyB_rev_eq_unit hu hw]
    · rw [r_mul_assoc, polyA_rev_eq_unit hu hw]
  have h1 : rMul (rSub u rOne) (rSub ub rOne) = rMul (rNeg (rPow (rSub u rOne) 2)) ub := by
    rw [norm_sq_sub hu (r_mul_one rOne), r_mul_one]
  have h2 : rPow (rMul (rSub u w) (rSub ub wb)) 2 =
            rMul (rPow (rSub u w) 4) (rMul (rPow ub 2) (rPow wb 2)) := by
    rw [norm_sq_sub hu hw]
    have hp2 : ∀ a : R, rPow a 2 = rMul a a := fun a => by simp only [rPow, r_one_mul]
    have hp4 : rPow (rSub u w) 4 = rMul (rPow (rSub u w) 2) (rPow (rSub u w) 2) := r_pow_add _ 2 2
    rw [hp2, hp4, hp2 ub, hp2 wb, r_neg_mul, r_neg_mul_neg]
    have hprod4 : ∀ (a b c d : R), rMul (rMul a b) (rMul c d) = rMul (rMul a c) (rMul b d) := by
      intro a b c d; rw [r_mul_assoc, r_mul_swap_left b c, ← r_mul_assoc]
    rw [hprod4 (rPow (rSub u w) 2), hprod4 ub wb ub wb]
  have hw2 : rMul (rPow w 2) (rPow wb 2) = rOne := rPow_mul_inv hw 2
  have h3 : rMul (rSub u (rPow w 2)) (rSub ub (rPow wb 2)) =
            rMul (rNeg (rPow (rSub u (rPow w 2)) 2)) (rMul ub (rPow wb 2)) :=
    norm_sq_sub hu hw2
  have h4 : rMul (rSub w rOne) (rSub wb rOne) = rMul (rNeg (rPow (rSub w rOne) 2)) wb := by
    rw [norm_sq_sub hw (r_mul_one rOne), r_mul_one]
  rw [hlhs] at hpoly
  rw [hpoly, h1, h2, h3, h4]
  have hub4 : rPow ub 4 = rMul ub (rMul (rPow ub 2) ub) := by
    have ha : rPow ub 4 = rMul (rPow ub 3) ub := rfl
    have hb : rPow ub 3 = rMul ub (rPow ub 2) := by simp only [rPow]; rw [r_mul_comm _ ub]
    rw [ha, hb, r_mul_assoc]
  have hwb5 : rPow wb 5 = rMul (rPow wb 2) (rMul (rPow wb 2) wb) := by
    have ha : rPow wb 5 = rMul (rPow wb 4) wb := rfl
    have hb : rPow wb 4 = rMul (rPow wb 2) (rPow wb 2) := r_pow_add wb 2 2
    rw [ha, hb, r_mul_assoc]
  -- Cancel the inner pair of negations on RHS and pull the single outer negation out
  rw [r_neg_mul (rPow (rSub u (rPow w 2)) 2), r_neg_mul (rPow (rSub w rOne) 2), r_neg_mul_neg,
      r_neg_mul (rPow (rSub u rOne) 2), r_neg_mul, r_neg_mul]
  congr 1
  rw [hub4, hwb5]
  repeat rw [r_mul_assoc]
  congr 1
  rw [r_mul_swap_left ub (rPow (rSub u w) 4)]; congr 1
  rw [r_mul_swap_left (rPow wb 2) (rPow (rSub u (rPow w 2)) 2),
      r_mul_swap_left (rPow ub 2) (rPow (rSub u (rPow w 2)) 2),
      r_mul_swap_left ub (rPow (rSub u (rPow w 2)) 2)]; congr 1
  rw [r_mul_swap_left (rPow wb 2) (rPow (rSub w rOne) 2),
      r_mul_swap_left ub (rPow (rSub w rOne) 2),
      r_mul_swap_left (rPow wb 2) (rPow (rSub w rOne) 2),
      r_mul_swap_left (rPow ub 2) (rPow (rSub w rOne) 2),
      r_mul_swap_left ub (rPow (rSub w rOne) 2)]; congr 1
  congr 1; congr 1
  rw [r_mul_swap_left (rPow wb 2) ub]

-- Boundary vanishing identities `B(w^k, w) + w^(k^2) * A(w) = 0` for `k = 0, 1, 2`
private def pB_at (uPoly : Poly3) : Poly3 :=
  let c2 := p3Add (p3Pow p3Y 3) (p3Add (p3Pow p3Y 2) (p3Add (p3Mul (p3Const 3) p3Y) (p3Const 1)))
  let inner :=
    p3Add (p3Sub (p3Add (p3Sub (p3Pow uPoly 4)
                               (p3Mul (p3Const 2) (p3Mul (p3Pow uPoly 3) (p3Add p3Y (p3Const 1)))))
                        (p3Mul (p3Pow uPoly 2) c2))
                 (p3Mul (p3Const 2) (p3Mul uPoly (p3Add (p3Pow p3Y 3) (p3Pow p3Y 2)))))
          (p3Pow p3Y 4)
  p3Mul (p3Neg (p3Sub p3Y (p3Const 1))) inner

private theorem pBoundary0_check : p3Add (pB_at (p3Const 1)) pA = p3Zero := by decide
private theorem pBoundary1_check : p3Add (pB_at p3Y) (p3Mul p3Y pA) = p3Zero := by decide
private theorem pBoundary2_check : p3Add (pB_at (p3Pow p3Y 2)) (p3Mul (p3Pow p3Y 4) pA) = p3Zero := by decide

/-- **3-Term AP Boundary Vanishing (`k = 0, 1, 2`, Every `CommRing R`):**
    `B(1, w) + A(w) = 0`, `B(w, w) + w * A(w) = 0`, `B(w^2, w) + w^4 * A(w) = 0`. -/
theorem thm1_boundary_vanishing (w : R) :
    rAdd (polyB rOne w) (polyA w) = rZero ∧
    rAdd (polyB w w) (rMul w (polyA w)) = rZero ∧
    rAdd (polyB (rPow w 2) w) (rMul (rPow w 4) (polyA w)) = rZero := by
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (evalPoly3 rZero w rZero) pBoundary0_check
    simp only [pB_at, p3Zero, evalPoly3, evalPoly3_add, evalPoly3_sub, evalPoly3_mul,
               evalPoly3_neg, evalPoly3_pow, evalPoly3_Y, evalPoly3_const, r_int_one, eval_pA] at h
    exact h
  · have h := congrArg (evalPoly3 rZero w rZero) pBoundary1_check
    simp only [pB_at, p3Zero, evalPoly3, evalPoly3_add, evalPoly3_sub, evalPoly3_mul,
               evalPoly3_neg, evalPoly3_pow, evalPoly3_Y, evalPoly3_const, r_int_one, eval_pA] at h
    exact h
  · have h := congrArg (evalPoly3 rZero w rZero) pBoundary2_check
    simp only [pB_at, p3Zero, evalPoly3, evalPoly3_add, evalPoly3_sub, evalPoly3_mul,
               evalPoly3_neg, evalPoly3_pow, evalPoly3_Y, evalPoly3_const, r_int_one, eval_pA] at h
    exact h

/-! ## 3. Antipodal Pair `S = {0, m, a, b}` Over Any `CommRing R` (not used in paper.tex) -/

private def pAntipodalEven : Poly3 :=
  p3Det4
    (p3Const 1) (p3Const 1)    (p3Const 1) (p3Const 1)
    (p3Const 1) (p3Const (-1)) (p3Const 1) (p3Const 1)
    (p3Const 1) (p3Const 1)    p3X         p3Z
    (p3Const 1) (p3Const 1)    p3Z         p3Y

private def pAntipodalEvenRHS : Poly3 :=
  p3Mul (p3Const (-2))
    (p3Det3
      (p3Const 1) (p3Const 1) (p3Const 1)
      (p3Const 1) p3X         p3Z
      (p3Const 1) p3Z         p3Y)

private def pAntipodalMixed : Poly3 :=
  p3Det4
    (p3Const 1) (p3Const 1)    (p3Const 1) (p3Const 1)
    (p3Const 1) (p3Const (-1)) (p3Const 1) (p3Const (-1))
    (p3Const 1) (p3Const 1)    p3X         p3Z
    (p3Const 1) (p3Const (-1)) p3Z         (p3Neg p3Y)

private def pAntipodalMixedRHS : Poly3 :=
  p3Mul (p3Const 2)
    (p3Add (p3Mul (p3Sub p3X (p3Const 1)) (p3Sub p3Y (p3Const 1)))
           (p3Pow (p3Sub p3Z (p3Const 1)) 2))

private theorem pAntipodalEven_check : pAntipodalEven = pAntipodalEvenRHS := by decide
private theorem pAntipodalMixed_check : pAntipodalMixed = pAntipodalMixedRHS := by decide

/-- **Antipodal Pair (Both-Even Case, Every `CommRing R`):**
    `det F_{2m}[{0, m, a, b}] = -2 * det F_{2m}[{0, a, b}]`. -/
theorem prop25_antipodal_even_even (u v t : R) :
    det4
      rOne rOne rOne rOne
      rOne (rNeg rOne) rOne rOne
      rOne rOne u t
      rOne rOne t v
    = rMul (rInt (-2)) (det3 rOne rOne rOne rOne u t rOne t v) := by
  have h := congrArg (evalPoly3 u v t) pAntipodalEven_check
  simp only [pAntipodalEven, pAntipodalEvenRHS, evalPoly3_det4, evalPoly3_det3,
             evalPoly3_mul, evalPoly3_X, evalPoly3_Y, evalPoly3_Z,
             evalPoly3_const, r_int_one, r_int_neg_one] at h
  exact h

/-- **Antipodal Pair (Even-Odd Case, Every `CommRing R`):**
    `det F_{2m}[{0, m, a, b}] = 2 * ((u - 1) * (v - 1) + (t - 1)^2)`. -/
theorem prop25_antipodal_even_odd (u v t : R) :
    det4
      rOne rOne rOne rOne
      rOne (rNeg rOne) rOne (rNeg rOne)
      rOne rOne u t
      rOne (rNeg rOne) t (rNeg v)
    = rMul (rInt 2) (rAdd (rMul (rSub u rOne) (rSub v rOne)) (rPow (rSub t rOne) 2)) := by
  have h := congrArg (evalPoly3 u v t) pAntipodalMixed_check
  simp only [pAntipodalMixed, pAntipodalMixedRHS, evalPoly3_det4, evalPoly3_mul, evalPoly3_add,
             evalPoly3_sub, evalPoly3_neg, evalPoly3_pow, evalPoly3_X, evalPoly3_Y, evalPoly3_Z,
             evalPoly3_const, r_int_one, r_int_neg_one] at h
  exact h

end RingOps

/-- Standard `CommRing Int` instance so all theorems above apply immediately to `Int`. -/
instance : CommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  mul_add := Int.mul_add

/-! ## 4. paper.tex Theorem 7.5(1): `N = 110` Second-Order Anisotropic Quadratic Form over `F_11` -/

/-- The `B_3 = {0, 1, 3}` quadratic form `Q_{B_3}(0, x, y) = 10 x^2 + 9 x y + 6 y^2`. -/
def Q_B3 (x y : Int) : Int :=
  10 * x * x + 9 * x * y + 6 * y * y

/-- Full 3-variable quadratic form `Q_{B_3}(j_0, j_1, j_3) = ∑_{a,b ∈ {0,1,3}} 2^(ab) v_a v_b j_a j_b`
    with `v = (6, 4, 1)` on `B_3 = {0, 1, 3}` and `w = 2 ∈ F_11^×`. -/
def Q_B3_full (j0 j1 j3 : Int) : Int :=
  let pts : List (Nat × Int × Int) := [(0, 6, j0), (1, 4, j1), (3, 1, j3)]
  pts.foldl (fun acc (a, va, ja) =>
    pts.foldl (fun acc2 (b, vb, jb) =>
      acc2 + ((2 ^ (a * b) : Nat) : Int) * va * vb * ja * jb) acc) 0

/-- Calibration of `F_10(2)[B_3, B_3] mod 11`:
    1. `w = 2` has exact multiplicative order `10` modulo `11`,
    2. `v = (6, 4, 1)` lies in the kernel of `F_10(2)[{0,1,3}, {0,1,3}]` mod `11`,
    3. Discriminant `9^2 - 4*10*6 ≡ 6 (mod 11)` is a quadratic non-residue mod `11`. -/
theorem n110_B3_kernel_and_disc :
    (2 ^ 10 % 11 = 1 ∧ 2 ^ 5 % 11 ≠ 1 ∧ 2 ^ 2 % 11 ≠ 1) ∧
    ((1 * 6 + 1 * 4 + 1 * 1) % 11 = 0 ∧
     (1 * 6 + 2 * 4 + 8 * 1) % 11 = 0 ∧
     (1 * 6 + 8 * 4 + 512 * 1) % 11 = 0) ∧
    ((9 * 9 - 4 * 10 * 6 : Int) % 11 = 6) ∧
    (∀ t : Fin 11, (t.val * t.val) % 11 ≠ 6) := by
  decide

/-- Exact expansion: `Q_B3_full 0 x y ≡ 10*x^2 + 9*x*y + 6*y^2 (mod 11)` for ALL `x, y : Int`. -/
theorem Q_B3_full_zero_shift (x y : Int) :
    Q_B3_full 0 x y % 11 = Q_B3 x y % 11 := by
  unfold Q_B3_full Q_B3
  simp only [List.foldl]
  have hdiff :
      (0 + 1 * 6 * 6 * 0 * 0 + 1 * 6 * 4 * 0 * x + 1 * 6 * 1 * 0 * y +
       1 * 4 * 6 * x * 0 + 2 * 4 * 4 * x * x + 8 * 4 * 1 * x * y +
       1 * 1 * 6 * y * 0 + 8 * 1 * 4 * y * x + 512 * 1 * 1 * y * y) =
      (10 * x * x + 9 * x * y + 6 * y * y) + 11 * (2 * x * x + 5 * x * y + 46 * y * y) := by
    have hxy : y * x = x * y := Int.mul_comm y x
    have ha : (8 : Int) * 1 * 4 * (y * x) = 32 * (x * y) := by rw [hxy]; omega
    have hb : (8 : Int) * 4 * 1 * x * y = 32 * (x * y) := by
      rw [Int.mul_assoc, Int.mul_assoc]; omega
    have hc : (2 : Int) * 4 * 4 * x * x = 32 * (x * x) := by
      rw [Int.mul_assoc, Int.mul_assoc]; omega
    have hd : (512 : Int) * 1 * 1 * y * y = 512 * (y * y) := by
      rw [Int.mul_assoc, Int.mul_assoc]; omega
    have he1 : (10 : Int) * x * x = 10 * (x * x) := Int.mul_assoc _ _ _
    have he2 : (9 : Int) * x * y = 9 * (x * y) := Int.mul_assoc _ _ _
    have he3 : (6 : Int) * y * y = 6 * (y * y) := Int.mul_assoc _ _ _
    have hf1 : (2 : Int) * x * x = 2 * (x * x) := Int.mul_assoc _ _ _
    have hf2 : (5 : Int) * x * y = 5 * (x * y) := Int.mul_assoc _ _ _
    have hf3 : (46 : Int) * y * y = 46 * (y * y) := Int.mul_assoc _ _ _
    have hg : (8 : Int) * 1 * 4 * y * x = 8 * 1 * 4 * (y * x) := Int.mul_assoc _ _ _
    rw [hg, ha, hb, hc, hd, he1, he2, he3, hf1, hf2, hf3]
    omega
  change (0 + 1 * 6 * 6 * 0 * 0 + 1 * 6 * 4 * 0 * x + 1 * 6 * 1 * 0 * y +
          1 * 4 * 6 * x * 0 + 2 * 4 * 4 * x * x + 8 * 4 * 1 * x * y +
          1 * 1 * 6 * y * 0 + 8 * 1 * 4 * y * x + 512 * 1 * 1 * y * y) % 11 = _
  rw [hdiff, Int.add_mul_emod_self_left]

/-- **paper.tex Theorem 7.5(1) (`N = 110` Anisotropic Form over `F_11`, Kernel `decide`):**
    `10 x^2 + 9 x y + 6 y^2 ≡ 0 (mod 11) ↔ x = 0 ∧ y = 0` for all `x, y : Fin 11`. -/
theorem n110_anisotropic_fin11 :
    ∀ x y : Fin 11,
      (10 * x.val * x.val + 9 * x.val * y.val + 6 * y.val * y.val) % 11 = 0 ↔
      (x.val = 0 ∧ y.val = 0) := by
  decide

private theorem term_mod11 (c a b : Int) :
    (c * a * b) % 11 = (c * (a % 11) * (b % 11)) % 11 := by
  rw [Int.mul_emod (c * a) b 11, Int.mul_emod c a 11,
      Int.mul_emod (c * (a % 11)) (b % 11) 11, Int.mul_emod c (a % 11) 11,
      Int.emod_emod, Int.emod_emod]

/-- **paper.tex Theorem 7.5(1) (`N = 110` Anisotropic Form over ALL `Int`):**
    `Q_{B_3}(x, y) = 10 x^2 + 9 x y + 6 y^2 ≡ 0 (mod 11) ↔ x ≡ 0 (mod 11) ∧ y ≡ 0 (mod 11)`. -/
theorem n110_anisotropic_int (x y : Int) :
    Q_B3 x y % 11 = 0 ↔ (x % 11 = 0 ∧ y % 11 = 0) := by
  have hx0 : 0 ≤ x % 11 := Int.emod_nonneg x (by decide)
  have hx11 : x % 11 < 11 := Int.emod_lt_of_pos x (by decide)
  have hy0 : 0 ≤ y % 11 := Int.emod_nonneg y (by decide)
  have hy11 : y % 11 < 11 := Int.emod_lt_of_pos y (by decide)
  let xf : Fin 11 := ⟨(x % 11).toNat, by omega⟩
  let yf : Fin 11 := ⟨(y % 11).toNat, by omega⟩
  have hxf : (xf.val : Int) = x % 11 := by simp [xf]; omega
  have hyf : (yf.val : Int) = y % 11 := by simp [yf]; omega
  have hcongr : Q_B3 x y % 11 = Q_B3 (x % 11) (y % 11) % 11 := by
    unfold Q_B3
    rw [Int.add_emod, Int.add_emod (10 * x * x),
        term_mod11 10 x x, term_mod11 9 x y, term_mod11 6 y y,
        ← Int.add_emod (10 * (x % 11) * (x % 11)), ← Int.add_emod]
  have hmod : Q_B3 x y % 11 = ((10 * xf.val * xf.val + 9 * xf.val * yf.val + 6 * yf.val * yf.val) % 11 : Nat) := by
    rw [hcongr]
    unfold Q_B3
    rw [← hxf, ← hyf]
    have hnat : ((10 * xf.val * xf.val + 9 * xf.val * yf.val + 6 * yf.val * yf.val : Nat) : Int) =
                10 * (xf.val : Int) * (xf.val : Int) + 9 * (xf.val : Int) * (yf.val : Int) +
                6 * (yf.val : Int) * (yf.val : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul]; rfl
    rw [← hnat]
    omega
  rw [hmod]
  have hfin := n110_anisotropic_fin11 xf yf
  constructor
  · intro h0
    have h0' : (10 * xf.val * xf.val + 9 * xf.val * yf.val + 6 * yf.val * yf.val) % 11 = 0 := by omega
    have ⟨hx_z, hy_z⟩ := hfin.mp h0'
    omega
  · rintro ⟨hx_z, hy_z⟩
    have hxz : xf.val = 0 := by omega
    have hyz : yf.val = 0 := by omega
    have h0' := hfin.mpr ⟨hxz, hyz⟩
    omega

end CarageaLee

#print axioms CarageaLee.thm1_det_expansion
#print axioms CarageaLee.thm1_poly_identity
#print axioms CarageaLee.thm1_unit_modulus_identity
#print axioms CarageaLee.thm1_boundary_vanishing
#print axioms CarageaLee.prop25_antipodal_even_even
#print axioms CarageaLee.prop25_antipodal_even_odd
#print axioms CarageaLee.n110_B3_kernel_and_disc
#print axioms CarageaLee.Q_B3_full_zero_shift
#print axioms CarageaLee.n110_anisotropic_fin11
#print axioms CarageaLee.n110_anisotropic_int
