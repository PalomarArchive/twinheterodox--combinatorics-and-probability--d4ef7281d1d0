module

public import TilingBoxes.LocalPivot

@[expose] public section
noncomputable section
namespace TilingBoxes
open Matrix
variable {R : Type*} [CommRing R]

theorem unit_diagonal (A : Matrix (Fin 2) (Fin 2) R) (h : IsUnit (A 0 0)) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) R, IsUnit P ∧ IsUnit Q ∧
      ∃ d, P*A*Q = !![1,0;0,d] := by
  obtain ⟨t,ht⟩ := isUnit_iff_exists_inv'.mp h
  let P := !![t,0;-(A 1 0*t),1]
  let Q := !![1,-(t*A 0 1);0,1]
  let d := A 1 1 - (A 1 0*t)*A 0 1
  have he : P*A = !![1,t*A 0 1;0,d] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [P,Matrix.mul_apply,Fin.sum_univ_two,d,mul_assoc,ht,sub_eq_add_neg,add_comm]
  refine ⟨P,Q,?_,?_,d,?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det,det_fin_two]
    simpa [P] using (isUnit_iff_exists_inv.mpr ⟨A 0 0,ht⟩ : IsUnit t)
  · rw [Matrix.isUnit_iff_isUnit_det,det_fin_two]
    simp [Q]
  rw [he]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Q,Matrix.mul_apply,Fin.sum_univ_two]

theorem pivot_diagonal (A : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) (h : IsUnit (A i j)) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) R, IsUnit P ∧ IsUnit Q ∧
      ∃ d, P*A*Q = !![1,0;0,d] := by
  let S := fun k : Fin 2 ↦ if k = 0 then (1 : Matrix (Fin 2) (Fin 2) R) else !![0,1;1,0]
  have hu (k : Fin 2) : IsUnit (S k) := by
    unfold S
    split
    · exact isUnit_one
    rw [Matrix.isUnit_iff_isUnit_det,det_fin_two]
    simp
  have he : (S i * A * S j) 0 0 = A i j := by
    fin_cases i <;> fin_cases j <;> simp [S,Matrix.mul_apply,Fin.sum_univ_two]
    all_goals simp [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  obtain ⟨P,Q,hp,hq,d,hd⟩ := unit_diagonal (S i * A * S j) (he ▸ h)
  exact ⟨P * S i, S j * Q, hp.mul (hu i),(hu j).mul hq,d, by simpa only [mul_assoc] using hd⟩

end TilingBoxes
