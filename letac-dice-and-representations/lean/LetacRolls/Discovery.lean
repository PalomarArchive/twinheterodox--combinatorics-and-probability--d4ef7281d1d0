module

public import LetacRolls.Early

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset
open scoped Classical
variable {A B : Die} {a : ℝ}

def residue (A B : Die) (p : ℤ × ℤ) := A.weight p.1 * B.weight p.2

/-- When a new weight first occurs, its other summands involve earlier labels.
One nominated summand may be treated separately. -/
theorem Small.discover (s : Small A B a) (bound : tight A B) {y : ℤ} (hy : y ∈ B.light)
    (P Q : ℝ → Prop) (p₀ : P 0) (q₀ : Q 0) (pq : ∀ t, Q t → P t)
    (rule : ∀ i ∈ A.labels, ∀ j ∈ B.labels, j < y → i+j=base A+y →
      (i ∈ A.light ∨ j ∈ B.light) →
      Q (A.weight i*B.weight j) ∨ (P (A.weight i*B.weight j) ∧ (i,j)=(s.firstA,s.firstB))) :
    ∃ u v, P u ∧ Q v ∧ B.weight y = 1-u-v := by
  let S := pairs A B (base A+y)
  have hm : base A ∈ A.labels := min'_mem ..
  have ht : (base A,y) ∈ S := mem_pairs.mpr ⟨hm,(mem_filter.mp hy).1,rfl⟩
  have mixed_eq := s.eq.all_mixed (show (mixed A B (base A+y)).Nonempty from
    ⟨(base A,y),mem_filter.mpr ⟨ht,Or.inr hy⟩⟩)
  let E := S.erase (base A,y)
  have hr (p) (hp : p ∈ E) :
      Q (residue A B p) ∨ (P (residue A B p) ∧ p=(s.firstA,s.firstB)) := by
    rcases p with ⟨i,j⟩
    obtain ⟨hne,h⟩ := mem_erase.mp hp
    obtain ⟨hi,hj,he⟩ := mem_pairs.mp h
    have hn : i ≠ base A := fun hi ↦ hne (Prod.ext hi (show j=y by omega))
    have hl : base A ≤ i := A.labels.min'_le _ hi
    have hq : (i,j) ∈ mixed A B (base A+y) := by rw [mixed_eq];exact h
    have hf := (mem_filter.mp hq).2
    exact rule i hi j hj (by omega) he hf
  have all (p) (hp : p ∈ E) : P (residue A B p) := (hr p hp).elim (pq _) And.left
  have he : B.weight y + (∑ p ∈ E, residue A B p) = 1 := by
    have hh := s.eq.normalized (show S.Nonempty from ⟨_,ht⟩)
    rw [← add_sum_erase S _ ht,s.eq.unit hm (s.eq.maximal (least A B)).1,one_mul] at hh
    exact hh
  have size : E.card ≤ 2 := by
    have hn : S.card ≤ 3 := bound _
    rw [show E=S.erase (base A,y) from rfl,card_erase_of_mem ht]
    omega
  by_cases hn : E.Nonempty
  · obtain ⟨p,hp⟩ := hn
    rw [← add_sum_erase E _ hp] at he
    by_cases hn : (E.erase p).Nonempty
    · have hcard : (E.erase p).card = 1 := by
        have := card_pos.mpr hn
        rw [card_erase_of_mem hp] at this ⊢
        omega
      obtain ⟨q,hq⟩ := card_eq_one.mp hcard
      rw [hq,sum_singleton] at he
      obtain ⟨hne,hqm⟩ := mem_erase.mp (show q ∈ E.erase p by simp [hq])
      rcases hr p hp with h|h
      · exact ⟨_,_,all q hqm,h,by linarith⟩
      have h' := (hr q hqm).resolve_right (fun t ↦ hne (t.2.trans h.2.symm))
      exact ⟨_,_,h.1,h',by linarith⟩
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at he
    exact ⟨_,_,all p hp,q₀,by linarith⟩
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at he
  exact ⟨_,_,p₀,q₀,by linarith⟩

end Letac.Rolls
