module

public import TilingBoxes.Presentation
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial

/-- Lattice coordinates for the two orientations. The first layer consists
of the initial right triangles and the last of the terminal left triangles. -/
abbrev RightTriangle (a b c : ℕ) :=
  {z : ℕ × ℕ // z.1 < b+c ∧ z.2 < a+z.1 ∧ z.2 < a+b ∧ z.1 ≤ c+z.2}

abbrev LeftTriangle (a b c : ℕ) :=
  {z : ℕ × ℕ // 0 < z.1 ∧ z.1 ≤ b+c ∧ z.2 < a+z.1 ∧ z.2 < a+b ∧ z.1 ≤ c+z.2}

def mark (a b c t i : ℕ) : RightTriangle a b c →₀ ℤ :=
  if h : t < b+c ∧ i < a+t ∧ i < a+b ∧ t ≤ c+i then
    Finsupp.single ⟨(t,i),h⟩ 1 else 0

/-- Sum of the three adjacent generators, dropping neighbors beyond the boundary. -/
def placement (a b c : ℕ) (z : LeftTriangle a b c) : RightTriangle a b c →₀ ℤ :=
  let t := z.val.1
  let i := z.val.2
  mark a b c t i + mark a b c (t-1) i +
    (if i = 0 then 0 else mark a b c (t-1) (i-1))

def neighbors (a b c : ℕ) : Submodule ℤ (RightTriangle a b c →₀ ℤ) :=
  Submodule.span ℤ (Set.range (placement a b c))

abbrev TriangleGroup (a b c : ℕ) := (RightTriangle a b c →₀ ℤ) ⧸ neighbors a b c

def trail (a t i : ℕ) (j : Fin a) :=
  (-1:ℤ)^i * (((X-1)^t * X^j.val : ℤ[X])).coeff i

theorem trail_recurrence (a t i : ℕ) :
    trail a (t+1) i + trail a t i + (if i = 0 then 0 else trail a t (i-1)) = 0 := by
  ext j
  have he : ((X-1)^(t+1) * X^j.val : ℤ[X]) =
      (X-1)^t * X^j.val * X - (X-1)^t * X^j.val := by rw [pow_succ];ring
  cases i with
  | zero =>
    simp [trail,he]
  | succ i =>
    simp only [Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,Pi.add_apply,Pi.zero_apply,
      trail,he,coeff_sub,coeff_mul_X,pow_succ (-1:ℤ)]
    ring

theorem trail_out {a t i : ℕ} (h : a + t ≤ i) : trail a t i = 0 := by
  ext j
  rw [trail,coeff_eq_zero_of_natDegree_lt,mul_zero,Pi.zero_apply]
  refine lt_of_le_of_lt (natDegree_mul_le) ?_
  rw [natDegree_X_pow,natDegree_pow,show (X-1 : ℤ[X]).natDegree = 1 by simpa using natDegree_X_sub_C (1:ℤ),mul_one]
  omega

theorem trail_start {a : ℕ} (i : Fin a) :
    trail a 0 i.val = (-1:ℤ)^i.val • (Pi.single i 1 : Fin a → ℤ) := by
  ext j
  simp [trail,coeff_X_pow,Pi.single_apply,Fin.ext_iff,eq_comm]

theorem trail_end {a : ℕ} (b c : ℕ) (i : Fin a) :
    trail a (b+c) (b+i.val) = (-1:ℤ)^(b+i.val) • column a b c i := rfl

end TilingBoxes
