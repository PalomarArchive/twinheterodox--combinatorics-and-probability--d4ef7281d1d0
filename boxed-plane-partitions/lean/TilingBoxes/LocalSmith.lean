module

public import TilingBoxes.TwoDiagonal
public import TilingBoxes.MonicBlock

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Matrix
universe u

theorem local_smith_two (b c : ℕ) {R : Type u} [CommRing R] [IsLocalRing R]
    (f : ℤ[X] →+* R) (hf : IsUnit (f X)) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) R, IsUnit P ∧ IsUnit Q ∧
      ∃ d : R, P * (carlitz 2 b c).map f * Q = f (smithProduct 2 b c 1) • !![1,0;0,d] := by
  have hi := weighted_ideal_map f hf (by decide : 0 < 2) b c
  rw [first_common (by decide : 0 < 2)] at hi
  obtain ⟨D,hD,i,j,hu⟩ := local_pivot ((carlitz 2 b c).map f) (f (smithProduct 2 b c 1)) hi
  obtain ⟨P,Q,hP,hQ,d,hd⟩ := pivot_diagonal D i j hu
  exact ⟨P,Q,hP,hQ,d,by rw [hD,Matrix.mul_smul,Matrix.smul_mul,hd]⟩

end TilingBoxes
