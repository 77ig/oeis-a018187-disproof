module

public import Init

/-!
# OEIS A018187: Disproof of the Matrix Test Equivalence for Restricted Perrin Pseudoprimes

Source: https://oeis.org/A018187 (comment by Dana Jacobsen, Aug 03 2016).

Conjecture: An unrestricted Perrin pseudoprime `n` (composite `n > 1` with `n ∣ A(n)`) is a
restricted Perrin pseudoprime (`n ∣ A(-n) + 1`, OEIS A018187) if and only if
`M^n ≡ M (mod n)` entrywise, where `M = [0, 1, 0; 0, 0, 1; 1, 1, 0]`.

Counterexample: `n = 52437986833 = 23 * 463 * 1453 * 3389`.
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

/-- Disproof of the A018187 matrix-test conjecture. -/
theorem disproof : ¬ (∀ n : Nat, IsRestricted n ↔ IsPerrinPsp n ∧ MatTest n) := by
  sorry

end A018187

end
