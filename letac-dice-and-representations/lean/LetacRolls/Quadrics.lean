module

public import LetacRolls.Gaps

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset Polynomial Matrix

variable {ι κ : Type} {d : ℕ}

def polar (u v : ι → ℚ) := vecMulVec u v + vecMulVec v u

def quad (G : Matrix (Fin d) ι ℚ) (p : Gap d) :=
  polar (G.row (left p)) (G.row (right p)) - polar (G.row (low p)) (G.row (high p))

theorem symmetric (G : Matrix (Fin d) ι ℚ) (p : Gap d) : (quad G p)ᵀ = quad G p := by
  ext i j
  simp only [quad,polar,transpose_apply,Matrix.sub_apply,Matrix.add_apply,vecMulVec_apply]
  ring

variable [Fintype ι]

/-- Evaluate a quadratic form on the polynomials, including both off-diagonal entries. -/
def evaluate (V : ι → ℚ[X]) (M : Matrix ι ι ℚ) :=
  ∑ i, ∑ j, C (M i j) * V i * V j

theorem evaluate_sub (V : ι → ℚ[X]) (M N : Matrix ι ι ℚ) :
    evaluate V (M-N) = evaluate V M - evaluate V N := by
  simp only [evaluate,Matrix.sub_apply,map_sub,sub_mul,sum_sub_distrib]

theorem evaluate_product (V : ι → ℚ[X]) (u v : ι → ℚ) :
    evaluate V (vecMulVec u v) = combine V u * combine V v := by
  unfold evaluate combine
  rw [sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [vecMulVec_apply,map_mul]
  ring

theorem evaluate_polar (V : ι → ℚ[X]) (u v : ι → ℚ) :
    evaluate V (polar u v) = 2*(combine V u * combine V v) := by
  have he (M N : Matrix ι ι ℚ) : evaluate V (M+N) = evaluate V M + evaluate V N := by
    simp only [evaluate,Matrix.add_apply,map_add,add_mul,sum_add_distrib]
  rw [polar,he,evaluate_product,evaluate_product]
  ring

theorem substitute (G : Matrix (Fin d) ι ℚ) (R : Matrix ι κ ℚ) (p : Gap d) :
    Rᵀ * quad G p * R = quad (G*R) p := by
  have aux (i : Fin d) : Rᵀ *ᵥ G.row i = (G*R).row i := by
    ext j
    simp only [Matrix.row,mulVec,transpose_apply,dotProduct]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  have aux' (i : Fin d) : G.row i ᵥ* R = (G*R).row i := rfl
  simp only [quad,polar,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,mul_vecMulVec,vecMulVec_mul,aux,aux']

theorem unit_entry (p q : Gap d) :
    quad (1 : Matrix (Fin d) (Fin d) ℚ) q (left p) (right p) = if p=q then 1 else 0 := by
  classical
  have hp := gap p
  have hq := gap q
  have hm := near q
  have aux (x y : Fin d) : vecMulVec ((1 : Matrix (Fin d) (Fin d) ℚ).row x) ((1 : Matrix (Fin d) (Fin d) ℚ).row y) (left p) (right p) = if x=left p ∧ y=right p then 1 else 0 := by
    simp only [vecMulVec_apply, Matrix.row,Matrix.one_apply]
    split_ifs <;> first | norm_num1; done | tauto
  simp only [quad,polar,Matrix.sub_apply,Matrix.add_apply,aux]
  have h₁ : ¬ (right q = left p ∧ left q = right p) := by omega
  have h₂ : ¬ (low q = left p ∧ high q = right p) := by omega
  have h₃ : ¬ (high q = left p ∧ low q = right p) := by omega
  have h₄ : (left q = left p ∧ right q = right p) ↔ p=q := ⟨fun h ↦ (endpoints h.1 h.2).symm,by rintro rfl;simp⟩
  simp only [h₁,h₂,h₃,h₄,ite_false,add_zero,sub_zero]

theorem independent {G : Matrix (Fin d) ι ℚ} (hG : LinearIndependent ℚ G.row) :
    LinearIndependent ℚ (quad G) := by
  classical
  obtain ⟨R,hR⟩ := mulVec_surjective_iff_exists_right_inverse.mp hG.mulVec_surjective
  refine Fintype.linearIndependent_iff.mpr fun u hu p ↦ ?_
  have eq := congrArg (fun N : Matrix ι ι ℚ ↦ (Rᵀ * N * R) (left p) (right p)) hu
  simpa only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    substitute,hR,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,unit_entry,
    mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply] using eq

end Letac.Rolls
