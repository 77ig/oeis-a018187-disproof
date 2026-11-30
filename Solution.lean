module

public import Init

/-!
# OEIS A018187: Disproof of the Matrix Test Equivalence for Restricted Perrin Pseudoprimes

Source: https://oeis.org/A018187 (comment by Dana Jacobsen, Aug 03 2016).

Complete, axiom-free, pure-`Init` Lean 4.35.0 disproof via the restricted Perrin pseudoprime
`n = 52437986833 = 23 * 463 * 1453 * 3389`.
-/

@[expose] public section

namespace A018187

/-- The Perrin sequence A001608: `A(0) = 3`, `A(1) = 0`, `A(2) = 2`,
`A(k + 3) = A(k + 1) + A(k)`. -/
def perrin : Nat → Int
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | k + 3 => perrin (k + 1) + perrin k

/-- The Perrin sequence at negative indices: `perrinNeg k = A(-k)`. -/
def perrinNeg : Nat → Int
  | 0 => 3
  | 1 => -1
  | 2 => 1
  | k + 3 => perrinNeg k - perrinNeg (k + 2)

/-- 3x3 integer matrices, represented entrywise on `Fin 3 × Fin 3`. -/
abbrev Mat3 := Fin 3 → Fin 3 → Int

/-- The 3x3 identity matrix. -/
def matOne : Mat3 := fun i j => if i = j then 1 else 0

/-- 3x3 integer matrix multiplication. -/
def matMul (A B : Mat3) : Mat3 :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

/-- Nonnegative integer power of a 3x3 integer matrix. -/
def matPow (A : Mat3) : Nat → Mat3
  | 0 => matOne
  | k + 1 => matMul (matPow A k) A

/-- The companion matrix `M = [0, 1, 0; 0, 0, 1; 1, 1, 0]`. -/
def M : Mat3
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | _, _ => 0

/-- Primality of a natural number. -/
def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-- `n` is an unrestricted Perrin pseudoprime: composite (`1 < n`, not prime) with `n ∣ A(n)`. -/
def IsPerrinPsp (n : Nat) : Prop :=
  1 < n ∧ ¬ IsPrime n ∧ (n : Int) ∣ perrin n

/-- `n` is a restricted Perrin pseudoprime (OEIS A018187): also `n ∣ A(-n) + 1`. -/
def IsRestricted (n : Nat) : Prop :=
  IsPerrinPsp n ∧ (n : Int) ∣ perrinNeg n + 1

/-- The matrix test `M^n ≡ M (mod n)` entrywise. -/
def MatTest (n : Nat) : Prop :=
  ∀ i j : Fin 3, (n : Int) ∣ matPow M n i j - M i j

end A018187

end

namespace A018187

private def matAdd (A B : Mat3) : Mat3 := fun i j => A i j + B i j
private def matSub (A B : Mat3) : Mat3 := fun i j => A i j - B i j
private def matTrace (A : Mat3) : Int := A 0 0 + A 1 1 + A 2 2
private def matEq (A B : Mat3) : Prop := ∀ i j : Fin 3, A i j = B i j

private def Minv : Mat3
  | ⟨0, _⟩, ⟨0, _⟩ => -1
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | _, _ => 0

private theorem forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private theorem matEq_refl (A : Mat3) : matEq A A := fun _ _ => rfl

private theorem matEq_trans {A B C : Mat3} (h1 : matEq A B) (h2 : matEq B C) : matEq A C :=
  fun i j => Eq.trans (h1 i j) (h2 i j)

private theorem matMul_congr {A A' B B' : Mat3} (hA : matEq A A') (hB : matEq B B') :
    matEq (matMul A B) (matMul A' B') := by
  intro i j
  simp only [matMul]
  rw [hA i 0, hA i 1, hA i 2, hB 0 j, hB 1 j, hB 2 j]

private theorem matMul_one_right (A : Mat3) : matEq (matMul A matOne) A := by
  intro i
  refine forall_fin3 ?_ ?_ ?_
  · simp [matMul, matOne]
  · simp [matMul, matOne]
  · simp [matMul, matOne]

private theorem matMul_add_left (A B C : Mat3) :
    matEq (matMul A (matAdd B C)) (matAdd (matMul A B) (matMul A C)) := by
  intro i j
  simp only [matMul, matAdd, Int.mul_add]
  omega

private theorem matMul_sub_left (A B C : Mat3) :
    matEq (matMul A (matSub B C)) (matSub (matMul A B) (matMul A C)) := by
  intro i j
  simp only [matMul, matSub, Int.mul_sub]
  omega

private theorem matMul_assoc (A B C : Mat3) :
    matEq (matMul (matMul A B) C) (matMul A (matMul B C)) := by
  intro i j
  simp only [matMul, Int.add_mul, Int.mul_add, Int.mul_assoc]
  omega

private theorem matPow_add (A : Mat3) (m : Nat) :
    ∀ n : Nat, matEq (matPow A (m + n)) (matMul (matPow A m) (matPow A n))
  | 0 => by
      intro i j
      exact (matMul_one_right (matPow A m) i j).symm
  | n + 1 => by
      have ih := matPow_add A m n
      have h1 : matEq (matPow A (m + (n + 1))) (matMul (matPow A (m + n)) A) := matEq_refl _
      have h2 : matEq (matMul (matPow A (m + n)) A) (matMul (matMul (matPow A m) (matPow A n)) A) :=
        matMul_congr ih (matEq_refl A)
      have h3 := matMul_assoc (matPow A m) (matPow A n) A
      exact matEq_trans h1 (matEq_trans h2 h3)

private theorem matTrace_congr {A B : Mat3} (h : matEq A B) : matTrace A = matTrace B := by
  simp only [matTrace]
  rw [h 0 0, h 1 1, h 2 2]

private theorem matTrace_add (A B : Mat3) :
    matTrace (matAdd A B) = matTrace A + matTrace B := by
  simp only [matTrace, matAdd]
  omega

private theorem matTrace_sub (A B : Mat3) :
    matTrace (matSub A B) = matTrace A - matTrace B := by
  simp only [matTrace, matSub]
  omega

private theorem M_cube : matEq (matPow M 3) (matAdd M matOne) :=
  forall_fin3
    (forall_fin3 rfl rfl rfl)
    (forall_fin3 rfl rfl rfl)
    (forall_fin3 rfl rfl rfl)

private theorem Minv_cube : matEq (matPow Minv 3) (matSub matOne (matPow Minv 2)) :=
  forall_fin3
    (forall_fin3 rfl rfl rfl)
    (forall_fin3 rfl rfl rfl)
    (forall_fin3 rfl rfl rfl)

private theorem perrin_eq_trace : ∀ k : Nat, perrin k = matTrace (matPow M k)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 => by
      rw [perrin, perrin_eq_trace (k + 1), perrin_eq_trace k]
      have h1 : matEq (matPow M (k + 3)) (matMul (matPow M k) (matPow M 3)) := matPow_add M k 3
      have h2 : matEq (matMul (matPow M k) (matPow M 3)) (matMul (matPow M k) (matAdd M matOne)) :=
        matMul_congr (matEq_refl _) M_cube
      have h3 : matEq (matMul (matPow M k) (matAdd M matOne))
          (matAdd (matMul (matPow M k) M) (matMul (matPow M k) matOne)) :=
        matMul_add_left _ _ _
      have h4 : matEq (matAdd (matMul (matPow M k) M) (matMul (matPow M k) matOne))
          (matAdd (matPow M (k + 1)) (matPow M k)) := by
        intro i j
        simp only [matAdd, matPow]
        rw [matMul_one_right (matPow M k) i j]
      have hall := matEq_trans h1 (matEq_trans h2 (matEq_trans h3 h4))
      rw [matTrace_congr hall, matTrace_add]

private theorem perrinNeg_eq_trace : ∀ k : Nat, perrinNeg k = matTrace (matPow Minv k)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 => by
      rw [perrinNeg, perrinNeg_eq_trace k, perrinNeg_eq_trace (k + 2)]
      have h1 : matEq (matPow Minv (k + 3)) (matMul (matPow Minv k) (matPow Minv 3)) :=
        matPow_add Minv k 3
      have h2 : matEq (matMul (matPow Minv k) (matPow Minv 3))
          (matMul (matPow Minv k) (matSub matOne (matPow Minv 2))) :=
        matMul_congr (matEq_refl _) Minv_cube
      have h3 : matEq (matMul (matPow Minv k) (matSub matOne (matPow Minv 2)))
          (matSub (matMul (matPow Minv k) matOne) (matMul (matPow Minv k) (matPow Minv 2))) :=
        matMul_sub_left _ _ _
      have h4 : matEq (matSub (matMul (matPow Minv k) matOne) (matMul (matPow Minv k) (matPow Minv 2)))
          (matSub (matPow Minv k) (matPow Minv (k + 2))) := by
        intro i j
        simp only [matSub]
        rw [matMul_one_right (matPow Minv k) i j, (matPow_add Minv k 2 i j).symm]
      have hall := matEq_trans h1 (matEq_trans h2 (matEq_trans h3 h4))
      rw [matTrace_congr hall, matTrace_sub]

/-- Lightweight unboxed 3x3 natural-number matrix for fast kernel reduction modulo `m`. -/
private structure Mat3N where
  a00 : Nat
  a01 : Nat
  a02 : Nat
  a10 : Nat
  a11 : Nat
  a12 : Nat
  a20 : Nat
  a21 : Nat
  a22 : Nat

private def Mat3N.beq (X Y : Mat3N) : Bool :=
  X.a00 == Y.a00 && X.a01 == Y.a01 && X.a02 == Y.a02 &&
  X.a10 == Y.a10 && X.a11 == Y.a11 && X.a12 == Y.a12 &&
  X.a20 == Y.a20 && X.a21 == Y.a21 && X.a22 == Y.a22

private theorem Mat3N.eq_of_beq {X Y : Mat3N} (h : X.beq Y = true) : X = Y := by
  cases X
  cases Y
  simp only [Mat3N.beq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩, h20⟩, h21⟩, h22⟩
  subst h00; subst h01; subst h02; subst h10; subst h11; subst h12; subst h20; subst h21; subst h22
  rfl

private def Mat3N.get (X : Mat3N) : Fin 3 → Fin 3 → Nat
  | ⟨0, _⟩, ⟨0, _⟩ => X.a00
  | ⟨0, _⟩, ⟨1, _⟩ => X.a01
  | ⟨0, _⟩, ⟨2, _⟩ => X.a02
  | ⟨1, _⟩, ⟨0, _⟩ => X.a10
  | ⟨1, _⟩, ⟨1, _⟩ => X.a11
  | ⟨1, _⟩, ⟨2, _⟩ => X.a12
  | ⟨2, _⟩, ⟨0, _⟩ => X.a20
  | ⟨2, _⟩, ⟨1, _⟩ => X.a21
  | ⟨2, _⟩, ⟨2, _⟩ => X.a22

private def Mat3N.trace (X : Mat3N) : Nat := X.a00 + X.a11 + X.a22

private def Mat3N.idMod (m : Nat) : Mat3N :=
  ⟨1 % m, 0, 0, 0, 1 % m, 0, 0, 0, 1 % m⟩

private def Mat3N.mulMod (m : Nat) (X Y : Mat3N) : Mat3N :=
  ⟨(X.a00 * Y.a00 + X.a01 * Y.a10 + X.a02 * Y.a20) % m,
   (X.a00 * Y.a01 + X.a01 * Y.a11 + X.a02 * Y.a21) % m,
   (X.a00 * Y.a02 + X.a01 * Y.a12 + X.a02 * Y.a22) % m,
   (X.a10 * Y.a00 + X.a11 * Y.a10 + X.a12 * Y.a20) % m,
   (X.a10 * Y.a01 + X.a11 * Y.a11 + X.a12 * Y.a21) % m,
   (X.a10 * Y.a02 + X.a11 * Y.a12 + X.a12 * Y.a22) % m,
   (X.a20 * Y.a00 + X.a21 * Y.a10 + X.a22 * Y.a20) % m,
   (X.a20 * Y.a01 + X.a21 * Y.a11 + X.a22 * Y.a21) % m,
   (X.a20 * Y.a02 + X.a21 * Y.a12 + X.a22 * Y.a22) % m⟩

private def stepsExp (acc : Nat) : List (Bool × Mat3N) → Nat
  | [] => acc
  | (b, _) :: rest => stepsExp (2 * acc + if b then 1 else 0) rest

private def checkPowSteps (m : Nat) (base : Mat3N) :
    Mat3N → List (Bool × Mat3N) → Mat3N → Bool
  | cur, [], target => cur.beq target
  | cur, (false, nxt) :: rest, target =>
      (Mat3N.mulMod m cur cur).beq nxt && checkPowSteps m base nxt rest target
  | cur, (true, nxt) :: rest, target =>
      (Mat3N.mulMod m (Mat3N.mulMod m cur cur) base).beq nxt && checkPowSteps m base nxt rest target

private def RelMod (m : Nat) (A : Mat3) (X : Mat3N) : Prop :=
  ∀ i j : Fin 3, A i j % (m : Int) = (X.get i j : Int) % (m : Int)

private theorem int_emod_natMod (m a : Nat) :
    (a : Int) % (m : Int) = ((a % m : Nat) : Int) % (m : Int) := by
  rw [Int.natCast_emod, Int.emod_emod]

private theorem int_add_emod_congr {a a' b b' m : Int}
    (ha : a % m = a' % m) (hb : b % m = b' % m) : (a + b) % m = (a' + b') % m := by
  rw [Int.add_emod, ha, hb, ← Int.add_emod]

private theorem int_mul_emod_congr {a a' b b' m : Int}
    (ha : a % m = a' % m) (hb : b % m = b' % m) : (a * b) % m = (a' * b') % m := by
  rw [Int.mul_emod, ha, hb, ← Int.mul_emod]

private theorem relMod_congr {m : Nat} {A B : Mat3} {X : Mat3N}
    (hAB : matEq A B) (hB : RelMod m B X) : RelMod m A X :=
  fun i j => Eq.trans (congrArg (fun z => z % (m : Int)) (hAB i j)) (hB i j)

private theorem relMod_one (m : Nat) : RelMod m matOne (Mat3N.idMod m) :=
  forall_fin3
    (forall_fin3 (int_emod_natMod m 1) rfl rfl)
    (forall_fin3 rfl (int_emod_natMod m 1) rfl)
    (forall_fin3 rfl rfl (int_emod_natMod m 1))

private theorem relMod_mul {m : Nat} {A B : Mat3} {X Y : Mat3N}
    (hA : RelMod m A X) (hB : RelMod m B Y) : RelMod m (matMul A B) (Mat3N.mulMod m X Y) := by
  intro i j
  have hdot : (matMul A B i j) % (m : Int) =
      (((X.get i 0 * Y.get 0 j + X.get i 1 * Y.get 1 j + X.get i 2 * Y.get 2 j : Nat) : Int)) %
        (m : Int) := by
    simp only [matMul, Int.natCast_add, Int.natCast_mul]
    exact int_add_emod_congr
      (int_add_emod_congr (int_mul_emod_congr (hA i 0) (hB 0 j))
        (int_mul_emod_congr (hA i 1) (hB 1 j)))
      (int_mul_emod_congr (hA i 2) (hB 2 j))
  have hmod :
      (((X.get i 0 * Y.get 0 j + X.get i 1 * Y.get 1 j + X.get i 2 * Y.get 2 j : Nat) : Int)) %
        (m : Int) =
      (((Mat3N.mulMod m X Y).get i j : Nat) : Int) % (m : Int) := by
    clear hdot
    revert j; revert i
    exact forall_fin3
      (forall_fin3 (int_emod_natMod m _) (int_emod_natMod m _) (int_emod_natMod m _))
      (forall_fin3 (int_emod_natMod m _) (int_emod_natMod m _) (int_emod_natMod m _))
      (forall_fin3 (int_emod_natMod m _) (int_emod_natMod m _) (int_emod_natMod m _))
  exact Eq.trans hdot hmod

private theorem relMod_of_checkPowSteps {m : Nat} {A : Mat3} {base : Mat3N}
    (hbase : RelMod m A base) :
    ∀ (steps : List (Bool × Mat3N)) (e : Nat) (cur target : Mat3N),
      RelMod m (matPow A e) cur →
      checkPowSteps m base cur steps target = true →
      RelMod m (matPow A (stepsExp e steps)) target
  | [], e, cur, target, hcur, hchk => by
      simp only [stepsExp]
      have heq : cur = target := Mat3N.eq_of_beq hchk
      rw [← heq]
      exact hcur
  | (false, nxt) :: rest, e, cur, target, hcur, hchk => by
      simp only [checkPowSteps, Bool.and_eq_true] at hchk
      have hnxt : Mat3N.mulMod m cur cur = nxt := Mat3N.eq_of_beq hchk.1
      have hsq : RelMod m (matPow A (2 * e + 0)) nxt := by
        rw [Nat.add_zero, Nat.two_mul, ← hnxt]
        exact relMod_congr (matPow_add A e e) (relMod_mul hcur hcur)
      exact relMod_of_checkPowSteps hbase rest (2 * e + 0) nxt target hsq hchk.2
  | (true, nxt) :: rest, e, cur, target, hcur, hchk => by
      simp only [checkPowSteps, Bool.and_eq_true] at hchk
      have hnxt : Mat3N.mulMod m (Mat3N.mulMod m cur cur) base = nxt := Mat3N.eq_of_beq hchk.1
      have hstep : RelMod m (matPow A (2 * e + 1)) nxt := by
        rw [Nat.two_mul, ← hnxt]
        have hpow : matEq (matPow A (e + e + 1)) (matMul (matMul (matPow A e) (matPow A e)) A) :=
          matMul_congr (matPow_add A e e) (matEq_refl A)
        exact relMod_congr hpow (relMod_mul (relMod_mul hcur hcur) hbase)
      exact relMod_of_checkPowSteps hbase rest (2 * e + 1) nxt target hstep hchk.2

private theorem relMod_trace {m : Nat} {A : Mat3} {X : Mat3N}
    (h : RelMod m A X) : matTrace A % (m : Int) = (X.trace : Int) % (m : Int) := by
  simp only [matTrace, Mat3N.trace, Int.natCast_add]
  exact int_add_emod_congr (int_add_emod_congr (h 0 0) (h 1 1)) (h 2 2)

private def witnessN : Nat := 52437986833

private def matM : Mat3N := ⟨0, 1, 0, 0, 0, 1, 1, 1, 0⟩

private def matMinv : Mat3N := ⟨witnessN - 1, 0, 1, 1, 0, 0, 0, 1, 0⟩

private def stepsM : List (Bool × Mat3N) := [
  (true, ⟨0, 1, 0, 0, 0, 1, 1, 1, 0⟩),
  (true, ⟨1, 1, 0, 0, 1, 1, 1, 1, 1⟩),
  (false, ⟨1, 2, 1, 1, 2, 2, 2, 3, 2⟩),
  (false, ⟨5, 9, 7, 7, 12, 9, 9, 16, 12⟩),
  (false, ⟨151, 265, 200, 200, 351, 265, 265, 465, 351⟩),
  (false, ⟨128801, 226030, 170625, 170625, 299426, 226030, 226030, 396655, 299426⟩),
  (true, ⟨19279819109, 8126280544, 7157447686, 7157447686, 26437266795, 8126280544, 8126280544, 15283728230, 26437266795⟩),
  (true, ⟨24627392864, 2063225667, 45599598539, 45599598539, 17789004570, 2063225667, 2063225667, 47662824206, 17789004570⟩),
  (false, ⟨9997310594, 2501724827, 21812128429, 21812128429, 31809439023, 2501724827, 2501724827, 24313853256, 31809439023⟩),
  (true, ⟨14790275346, 31823527088, 17633006022, 17633006022, 32423281368, 31823527088, 31823527088, 49456533110, 32423281368⟩),
  (false, ⟨5419736110, 44596808183, 42515949188, 42515949188, 47935685298, 44596808183, 44596808183, 34674770538, 47935685298⟩),
  (true, ⟨33183883876, 30328415840, 5042137470, 5042137470, 38226021346, 30328415840, 30328415840, 35370553310, 38226021346⟩),
  (true, ⟨2685272684, 13879264435, 4906933739, 4906933739, 7592206423, 13879264435, 13879264435, 18786198174, 7592206423⟩),
  (false, ⟨9290676530, 48241216286, 37794320679, 37794320679, 47084997209, 48241216286, 48241216286, 33597550132, 47084997209⟩),
  (false, ⟨43741344078, 7482347109, 31109235769, 31109235769, 22412593014, 7482347109, 7482347109, 38591582878, 22412593014⟩),
  (false, ⟨31498907163, 33936272505, 4245520744, 4245520744, 35744427907, 33936272505, 33936272505, 38181793249, 35744427907⟩),
  (true, ⟨28895019285, 20773839088, 155768481, 155768481, 29050787766, 20773839088, 20773839088, 20929607569, 29050787766⟩),
  (true, ⟨11638914832, 1204080575, 42016383268, 42016383268, 1217311267, 1204080575, 1204080575, 43220463843, 1217311267⟩),
  (false, ⟨50246987478, 1602784704, 43828626381, 43828626381, 41637627026, 1602784704, 1602784704, 45431411085, 41637627026⟩),
  (false, ⟨5594517215, 32583061250, 23142543919, 23142543919, 28737061134, 32583061250, 32583061250, 3287618336, 28737061134⟩),
  (false, ⟨16673470380, 11769810514, 9403906026, 9403906026, 26077376406, 11769810514, 11769810514, 21173716540, 26077376406⟩),
  (false, ⟨31262583492, 49280400457, 45144109068, 45144109068, 23968705727, 49280400457, 49280400457, 41986522692, 23968705727⟩),
  (true, ⟨37697739187, 17886251267, 51976213272, 51976213272, 37235965626, 17886251267, 17886251267, 17424477706, 37235965626⟩),
  (false, ⟨18336390402, 41139686746, 37020368338, 37020368338, 2918771907, 41139686746, 41139686746, 25722068251, 2918771907⟩),
  (true, ⟨2876553713, 28269851692, 42709998005, 42709998005, 45586551718, 28269851692, 28269851692, 18541862864, 45586551718⟩),
  (true, ⟨52194728104, 15575325612, 27820943927, 27820943927, 27577685198, 15575325612, 15575325612, 43396269539, 27577685198⟩),
  (true, ⟨5035301105, 16781365249, 22084846468, 22084846468, 27120147573, 16781365249, 16781365249, 38866211717, 27120147573⟩),
  (false, ⟨20162063373, 24152514659, 17392834440, 17392834440, 37554897813, 24152514659, 24152514659, 41545349099, 37554897813⟩),
  (false, ⟨27640144798, 21948166784, 14461962932, 14461962932, 42102107730, 21948166784, 21948166784, 36410129716, 42102107730⟩),
  (false, ⟨12445934894, 28692902388, 34790336086, 34790336086, 47236270980, 28692902388, 28692902388, 11045251641, 47236270980⟩),
  (false, ⟨48604194106, 45001334554, 37206701822, 37206701822, 33372909095, 45001334554, 45001334554, 29770049543, 33372909095⟩),
  (true, ⟨9171754516, 32208197746, 3091810288, 3091810288, 12263564804, 32208197746, 32208197746, 35300008034, 12263564804⟩),
  (false, ⟨43590123506, 10496746617, 46507792548, 46507792548, 37659929221, 10496746617, 10496746617, 4566552332, 37659929221⟩),
  (false, ⟨2279912472, 18239299768, 22799124710, 22799124710, 25079037182, 18239299768, 18239299768, 41038424478, 25079037182⟩),
  (false, ⟨4559824943, 36478599536, 45598249420, 45598249420, 50158074363, 36478599536, 36478599536, 29638862123, 50158074363⟩),
  (true, ⟨38758512007, 47878161892, 20519212239, 20519212239, 6839737413, 47878161892, 47878161892, 15959387298, 6839737413⟩)
]

private def targetM : Mat3N :=
  ⟨38758512007, 47878161892, 20519212239, 20519212239, 6839737413, 47878161892, 47878161892, 15959387298, 6839737413⟩

private def stepsMinv : List (Bool × Mat3N) := [
  (true, ⟨52437986832, 0, 1, 1, 0, 0, 0, 1, 0⟩),
  (true, ⟨0, 52437986832, 1, 1, 1, 52437986832, 52437986832, 0, 1⟩),
  (false, ⟨52437986831, 52437986832, 2, 2, 0, 52437986832, 52437986832, 1, 0⟩),
  (false, ⟨0, 4, 52437986830, 52437986830, 52437986830, 4, 4, 1, 52437986830⟩),
  (false, ⟨52437986809, 52437986818, 25, 25, 1, 52437986818, 52437986818, 10, 1⟩),
  (false, ⟨52437986659, 595, 52437986483, 52437986483, 52437986309, 595, 595, 245, 52437986309⟩),
  (true, ⟨52437871997, 598325, 52437600609, 52437600609, 52437485773, 598325, 598325, 212101, 52437485773⟩),
  (true, ⟨51001158713, 19048767166, 22954238793, 22954238793, 21517410673, 19048767166, 19048767166, 42003005959, 21517410673⟩),
  (false, ⟨33667423021, 19508639285, 30078553548, 30078553548, 11307989736, 19508639285, 19508639285, 49587192833, 11307989736⟩),
  (true, ⟨21855012648, 14768386955, 37629006909, 37629006909, 7046032724, 14768386955, 14768386955, 52397393864, 7046032724⟩),
  (false, ⟨51548822465, 51131296202, 48073909174, 48073909174, 47184744806, 51131296202, 51131296202, 46767218543, 47184744806⟩),
  (true, ⟨38634921404, 42479788387, 17434934611, 17434934611, 3631869182, 42479788387, 42479788387, 7476736165, 3631869182⟩),
  (true, ⟨28503459254, 35027713104, 46415086988, 46415086988, 22480559409, 35027713104, 35027713104, 29004813259, 22480559409⟩),
  (false, ⟨43449688709, 39904249045, 12126110712, 12126110712, 3137812588, 39904249045, 39904249045, 52030359757, 3137812588⟩),
  (false, ⟨559773214, 16971234015, 21662161326, 21662161326, 22221934540, 16971234015, 16971234015, 38633395341, 22221934540⟩),
  (false, ⟨32797145858, 43272283463, 361265610, 361265610, 33158411468, 43272283463, 43272283463, 43633549073, 33158411468⟩),
  (true, ⟨24216137137, 44683217429, 24018159263, 24018159263, 48234296400, 44683217429, 44683217429, 16263389859, 48234296400⟩),
  (true, ⟨12577550109, 26070713275, 27592200260, 27592200260, 40169750369, 26070713275, 26070713275, 1224926702, 40169750369⟩),
  (false, ⟨45096225088, 40334223390, 15689231078, 15689231078, 8347469333, 40334223390, 40334223390, 3585467635, 8347469333⟩),
  (false, ⟨10104972839, 39885299144, 15453757806, 15453757806, 25558730645, 39885299144, 39885299144, 2901070117, 25558730645⟩),
  (false, ⟨23256292388, 2474750207, 20186284342, 20186284342, 43442576730, 2474750207, 2474750207, 22661034549, 43442576730⟩),
  (false, ⟨9027809455, 34410585480, 51090283691, 51090283691, 7680106313, 34410585480, 34410585480, 33062882338, 7680106313⟩),
  (true, ⟨50462910921, 5278827576, 6287253138, 6287253138, 4312177226, 5278827576, 5278827576, 11566080714, 4312177226⟩),
  (false, ⟨35808633445, 34876951511, 36257581859, 36257581859, 19628228471, 34876951511, 34876951511, 18696546537, 19628228471⟩),
  (true, ⟨13158714208, 37823920616, 18719711374, 18719711374, 31878425582, 37823920616, 37823920616, 4105645157, 31878425582⟩),
  (true, ⟨43088702884, 49340758144, 14327608815, 14327608815, 4978324866, 49340758144, 49340758144, 11230380126, 4978324866⟩),
  (true, ⟨15495075343, 42556642170, 15751153343, 15751153343, 31246228686, 42556642170, 42556642170, 5869808680, 31246228686⟩),
  (false, ⟨15571454343, 51614924474, 44653230054, 44653230054, 7786697564, 51614924474, 51614924474, 43830167695, 7786697564⟩),
  (false, ⟨10353644119, 31334719232, 16852215552, 16852215552, 27205859671, 31334719232, 31334719232, 48186934784, 27205859671⟩),
  (false, ⟨50231779753, 22325984975, 46077735148, 46077735148, 43871528068, 22325984975, 22325984975, 15965733290, 43871528068⟩),
  (false, ⟨37509566327, 24660980252, 33601960177, 33601960177, 18673539671, 24660980252, 24660980252, 5824953596, 18673539671⟩),
  (true, ⟨28314542761, 16308011481, 596621337, 596621337, 28911164098, 16308011481, 16308011481, 16904632818, 28911164098⟩),
  (false, ⟨41310211035, 44695433682, 23708667838, 23708667838, 12580892040, 44695433682, 44695433682, 15966114687, 12580892040⟩),
  (false, ⟨50158074363, 34198687065, 29638862123, 29638862123, 27358949653, 34198687065, 34198687065, 11399562355, 27358949653⟩),
  (false, ⟨47878161892, 15959387297, 6839737413, 6839737413, 2279912472, 15959387297, 15959387297, 22799124710, 2279912472⟩),
  (true, ⟨41038424477, 13679474826, 43318336950, 43318336950, 31918774594, 13679474826, 13679474826, 4559824943, 31918774594⟩)
]

private def targetMinv : Mat3N :=
  ⟨41038424477, 13679474826, 43318336950, 43318336950, 31918774594, 13679474826, 13679474826, 4559824943, 31918774594⟩

private theorem relMod_M : RelMod witnessN M matM :=
  forall_fin3
    (forall_fin3 rfl rfl rfl)
    (forall_fin3 rfl rfl rfl)
    (forall_fin3 rfl rfl rfl)

private theorem relMod_Minv : RelMod witnessN Minv matMinv :=
  forall_fin3
    (forall_fin3 rfl rfl rfl)
    (forall_fin3 rfl rfl rfl)
    (forall_fin3 rfl rfl rfl)

private theorem relMod_M_pow : RelMod witnessN (matPow M witnessN) targetM := by
  have hexp : stepsExp 0 stepsM = witnessN := rfl
  have hchk : checkPowSteps witnessN matM (Mat3N.idMod witnessN) stepsM targetM = true := rfl
  rw [← hexp]
  exact relMod_of_checkPowSteps relMod_M stepsM 0 (Mat3N.idMod witnessN) targetM (relMod_one witnessN) hchk

private theorem relMod_Minv_pow : RelMod witnessN (matPow Minv witnessN) targetMinv := by
  have hexp : stepsExp 0 stepsMinv = witnessN := rfl
  have hchk : checkPowSteps witnessN matMinv (Mat3N.idMod witnessN) stepsMinv targetMinv = true := rfl
  rw [← hexp]
  exact relMod_of_checkPowSteps relMod_Minv stepsMinv 0 (Mat3N.idMod witnessN) targetMinv (relMod_one witnessN) hchk

private theorem witness_not_prime : ¬ IsPrime witnessN := by
  intro hp
  have hdvd : 23 ∣ witnessN := ⟨2279912471, rfl⟩
  cases hp.2 23 hdvd with
  | inl h1 => exact absurd h1 (by decide)
  | inr h2 => exact absurd h2 (by decide)

private theorem witness_dvd_perrin : (witnessN : Int) ∣ perrin witnessN := by
  rw [perrin_eq_trace]
  apply Int.dvd_of_emod_eq_zero
  rw [relMod_trace relMod_M_pow]
  rfl

private theorem witness_dvd_perrinNeg_add_one : (witnessN : Int) ∣ perrinNeg witnessN + 1 := by
  rw [perrinNeg_eq_trace]
  apply Int.dvd_of_emod_eq_zero
  rw [int_add_emod_congr (relMod_trace relMod_Minv_pow) rfl]
  rfl

private theorem witness_not_matTest : ¬ MatTest witnessN := by
  intro hmat
  have h00 : (witnessN : Int) ∣ matPow M witnessN 0 0 - M 0 0 := hmat 0 0
  have hrem : (matPow M witnessN 0 0 - M 0 0) % (witnessN : Int) = 0 :=
    Int.emod_eq_zero_of_dvd h00
  have hm00 : M 0 0 = 0 := rfl
  rw [hm00, Int.sub_zero, relMod_M_pow 0 0] at hrem
  exact absurd hrem (by decide)

/-- Disproof of the A018187 matrix-test conjecture via `n = 52437986833 = 23 * 463 * 1453 * 3389`. -/
public theorem disproof : ¬ (∀ n : Nat, IsRestricted n ↔ IsPerrinPsp n ∧ MatTest n) := by
  intro h
  have hpsp : IsPerrinPsp witnessN :=
    ⟨by decide, witness_not_prime, witness_dvd_perrin⟩
  have hrestr : IsRestricted witnessN :=
    ⟨hpsp, witness_dvd_perrinNeg_add_one⟩
  exact witness_not_matTest ((h witnessN).mp hrestr).2

end A018187
