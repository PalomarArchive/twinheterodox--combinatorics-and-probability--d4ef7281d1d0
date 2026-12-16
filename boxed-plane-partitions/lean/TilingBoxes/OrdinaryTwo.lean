module

public import TilingBoxes.Order

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset Matrix

theorem ordinary_two_smith (b c : ℕ) :
    let s := fun j ↦ eval 1 (smithProduct 2 b c j)
    s 1 ∣ s 2 ∧
    Ideal.span (Set.range fun z : Fin 2 × Fin 2 ↦ column 2 b c z.1 z.2) =
      Ideal.span ({s 1} : Set ℤ) ∧
    Associated (ordinary 2 b c).det (s 1 * s 2) ∧
    s 1 * s 2 = eval 1 (volume 2 b c) := by
  have he : eval 1 (smithProduct 2 b c 1) * eval 1 (smithProduct 2 b c 2) =
      eval 1 (volume 2 b c) := by
    rw [← smith_volume,show Icc 1 2 = ({1,2} : Finset ℕ) by decide]
    simp [eval_mul]
  exact ⟨_root_.map_dvd (evalRingHom (1:ℤ)) (smith_chain 2 b c (by decide : 1 ≤ 2)),
    ordinary_first_ideal (by decide) b c,he.symm ▸ ordinary_det 2 b c,he⟩

end TilingBoxes
