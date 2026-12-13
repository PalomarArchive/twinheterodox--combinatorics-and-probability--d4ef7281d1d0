module

public import LetacRolls.Rank

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset Polynomial Matrix
variable {A B : Die} {x : ℤ}

/-- The relations are given as symmetric rational matrices on probability classes.
A matrix is evaluated on the class masks, counting both off-diagonal terms. -/
def relations (B : Die) (d : ℕ) :=
  ∃ M : Fin ((d-1)*(d-2)/2) → Matrix ↥(classes B) ↥(classes B) ℚ,
    LinearIndependent ℚ M ∧ (∀ i, (M i)ᵀ = M i ∧ evaluate (classMask B) (M i) = 0) ∧
    ∃ i, (M i).rank = 3

/-- An irrational normalized weight already witnesses unfairness. -/
theorem class_products (h : uniform A B) (hd : dimension A ≤ 2) (hx : x ∈ A.labels)
    (hi : Irrational (A.weight x)) :
    3 ≤ degreeOf (A.weight x) ∧ degreeOf (A.weight x) ≤ (classes B).card ∧
    relations B (degreeOf (A.weight x)) := by
  obtain ⟨c⟩ := chart h hd hx hi
  have h₃ := c.degree h
  obtain ⟨l⟩ := last_exists (a:=A.weight x) (by omega)
  have hG := l.independent c h
  refine ⟨h₃,?_,?_⟩
  · simpa [hG.rank_matrix] using (l.rows B).rank_le_card_width
  let e := (Fintype.equivFinOfCardEq (gap_count (degreeOf (A.weight x)))).symm
  refine ⟨quad (l.rows B) ∘ e,(independent hG).comp _ e.injective,fun i ↦
    ⟨symmetric _ _,?_⟩,e.symm (initial h₃),?_⟩
  · rw [Function.comp_apply,quad,evaluate_sub,evaluate_polar,evaluate_polar,l.products c h,sub_self]
  · rw [Function.comp_apply,Equiv.apply_symm_apply,rank_three hG]

end Letac.Rolls
