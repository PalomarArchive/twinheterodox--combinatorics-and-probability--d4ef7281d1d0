module

public import LetacRolls.Special

@[expose] public section
noncomputable section
namespace Letac.Rolls.Exceptional
open Finset Polynomial

variable {A B : Die} {a : ℝ}

theorem posU (s : Small A B a) : 0 < ∑ i ∈ A.labels, U A i := by
  have hn : base A ∉ A.light := (s.eq.maximal (least A B)).1
  apply sum_pos' (fun i _ ↦ by unfold U;split <;> norm_num)
  exact ⟨base A,min'_mem _ A.nonempty,by simp [U,hn]⟩

theorem poly (s : Small A B a) (t : Alphabet B a specialC specialD) (h : Listed A B a specialC Exceptional.rows) :
    mask B (onB B a D) * mask B (onB B a P) =
      mask B (onB B a G) * mask B (onB B a G) := by
  have hu : mask A (U A) ≠ 0 := by
    intro he
    have hp := value_one A (U A)
    rw [he,eval_zero] at hp
    exact (posU s).ne hp
  apply mul_left_cancel₀ hu
  linear_combination mask B (onB B a P) * (from_rows s t h laws.1) -
    mask B (onB B a G) * (from_rows s t h laws.2)

theorem length_bound (s : Small A B a) (t : Alphabet B a specialC specialD) (h : Listed A B a specialC Exceptional.rows) :
    ∑ j ∈ B.labels, onB B a D j < ∑ j ∈ B.labels, onB B a G j := by
  have he := coefficient_bound B _ _ _ (poly s t h)
  have eq (j) : onB B a G j * onB B a G j = onB B a G j := by
    unfold onB G
    split <;> simp
  simp_rw [eq] at he
  rw [← sum_neg_distrib] at he
  apply lt_of_lt_of_le _ he
  apply sum_lt_sum
  · intro j _
    have ht := col_lt B a specialC j
    unfold onB
    generalize col B a specialC j = i at *
    interval_cases i <;> norm_num [P,D]
  obtain ⟨j,hj,hc⟩ := t.all_columns s (u:=3) (by decide)
  exact ⟨j,hj,by norm_num [onB,hc,D,P]⟩

theorem strict (s : Small A B a) (t : Alphabet B a specialC specialD) (h : Listed A B a specialC Exceptional.rows) :
    (∑ i ∈ A.labels, F A i)*(∑ j ∈ B.labels, onB B a G j) <
      (∑ i ∈ A.labels, U A i)*(∑ j ∈ B.labels, onB B a G j) := by
  have hu := congrArg (Polynomial.eval 1) (from_rows s t h laws.1)
  simp only [eval_mul,value_one] at hu
  rw [← hu]
  exact mul_lt_mul_of_pos_left (length_bound s t h) (posU s)

theorem bonus_at (i j : ℤ) : (bonus (cell A B a specialC (i,j)) : ℚ) =
    (U A i-F A i)*onB B a G j := by
  have ht := col_lt B a specialC j
  unfold cell onB
  generalize col B a specialC j = m at *
  by_cases hi : i ∈ A.light <;> interval_cases m <;> norm_num [bonus,hi,U,F,G]

theorem bonus_pos (s : Small A B a) (t : Alphabet B a specialC specialD) (h : Listed A B a specialC Exceptional.rows) :
    0 < ∑ k ∈ sums A B, ((types (cell A B a specialC) (pairs A B k)).map bonus).sum := by
  simp only [sum_types,sums,pairs]
  rw [sum_fiberwise_of_maps_to (fun _ h ↦ mem_image_of_mem _ h),sum_product]
  have ht := sub_pos.mpr (strict s t h)
  rw [← sub_mul,← sum_sub_distrib,sum_mul] at ht
  suffices 0 < ∑ i ∈ A.labels, ∑ j ∈ B.labels, (bonus (cell A B a specialC (i,j)) : ℚ) by
    exact_mod_cast this
  simpa only [bonus_at,← mul_sum] using ht

end Letac.Rolls.Exceptional
