module

public import TilingBoxes.Exponent
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset Matrix

theorem nonzero_volume (a b c : ℕ) : eval 1 (volume a b c) ≠ 0 := by
  rw [← smith_volume, prefix_product b c (le_refl a)]
  exact nonzero_minor b c (le_refl a)

theorem group_order (a b c : ℕ) :
    Nat.card (Presented a b c) = (eval 1 (volume a b c)).natAbs := by
  let A := ordinary a b c
  have ha : Associated A.det (eval 1 (volume a b c)) := ordinary_det a b c
  have hn : A.det ≠ 0 := ha.ne_zero_iff.mpr (nonzero_volume a b c)
  have hi : Function.Injective A.toLin' := mulVec_injective_of_det_ne_zero hn
  let e := LinearEquiv.ofInjective A.toLin' hi
  have hr : LinearMap.range A.toLin' = relations a b c := by
    rw [Matrix.range_toLin']
    rfl
  have he := Submodule.natAbs_det_equiv (LinearMap.range A.toLin') e
  change (LinearMap.det A.toLin').natAbs = Nat.card ((Fin a → ℤ) ⧸ LinearMap.range A.toLin') at he
  rw [LinearMap.det_toLin', hr, Int.natAbs_eq_iff_associated.mpr ha] at he
  exact he.symm

theorem finite_presented (a b c : ℕ) : Finite (Presented a b c) := by
  apply Nat.finite_of_card_ne_zero
  rw [group_order]
  exact Int.natAbs_ne_zero.mpr (nonzero_volume a b c)

end TilingBoxes
