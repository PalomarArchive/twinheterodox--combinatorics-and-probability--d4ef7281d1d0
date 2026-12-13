module

public import LetacRolls.Quadrics
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset Matrix
variable {ι : Type} [Fintype ι] {d : ℕ}

def model : Matrix (Fin 3) (Fin 3) ℚ := !![0,0,1;0,-2,0;1,0,0]

theorem model_rank : model.rank = 3 := by
  have hn : model.det ≠ 0 := by norm_num [model,det_fin_three]
  simpa using (linearIndependent_rows_of_det_ne_zero hn).rank_matrix

theorem pull_rank (V : Matrix (Fin 3) ι ℚ) (hv : LinearIndependent ℚ V.row) :
    (Vᵀ * model * V).rank = 3 := by
  obtain ⟨R,hR⟩ := mulVec_surjective_iff_exists_right_inverse.mp hv.mulVec_surjective
  have he : Rᵀ * (Vᵀ * model * V) * R = model := by
    rw [Matrix.mul_assoc _ _ R,Matrix.mul_assoc _ V R,hR,Matrix.mul_one,← Matrix.mul_assoc,
      ← transpose_mul,hR,transpose_one,Matrix.one_mul]
  refine le_antisymm ((rank_mul_le_right _ _).trans ?_) ?_
  · simpa using V.rank_le_card_height
  calc
    3 = model.rank := model_rank.symm
    _ = (Rᵀ * (Vᵀ * model * V) * R).rank := congrArg Matrix.rank he.symm
    _ ≤ (Rᵀ * (Vᵀ * model * V)).rank := rank_mul_le_left _ _
    _ ≤ _ := rank_mul_le_right _ _

omit [Fintype ι] in
theorem expanded (V : Matrix (Fin 3) ι ℚ) :
    Vᵀ * model * V = polar (V.row 0) (V.row 2) - polar (V.row 1) (V.row 1) := by
  ext i j
  simp [Matrix.mul_apply,Fin.sum_univ_succ,model,polar,Matrix.row,vecMulVec_apply]
  ring

def initial (hd : 3 ≤ d) : Gap d :=
  ⟨(⟨0,by omega⟩,⟨1,by omega⟩),mem_filter.mpr ⟨by simp,show 0 < (1:ℕ) from by decide⟩⟩

theorem rank_three {G : Matrix (Fin d) ι ℚ} (hG : LinearIndependent ℚ G.row) (hd : 3 ≤ d) :
    (quad G (initial hd)).rank = 3 := by
  let e : Fin 3 → Fin d := Fin.castLE hd
  let V : Matrix (Fin 3) ι ℚ := G.submatrix e id
  have hv : LinearIndependent ℚ V.row := hG.comp e (fun i j eq ↦ Fin.ext (congrArg (@Fin.val d) eq))
  have hh := pull_rank V hv
  rw [expanded] at hh
  have h₀ : left (initial hd) = e 0 := by apply Fin.ext;rfl
  have h₂ : right (initial hd) = e 2 := by apply Fin.ext;rfl
  have h₁ : low (initial hd) = e 1 := by apply Fin.ext;norm_num [low,high,left,right,initial,e]
  have h₃ : high (initial hd) = e 1 := by apply Fin.ext;norm_num [low,high,left,right,initial,e]
  rw [quad,h₀,h₂,h₁,h₃]
  exact hh

end Letac.Rolls
