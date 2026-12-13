module

public import LetacValues.First

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {a c : ℝ}

theorem uniform.thin_weights (h : uniform A B) (t : thin A B)
    (eA : A.values = {a,c}) (hn : a ≠ c) (ha : A.light.Nonempty)
    (hf : A.weight (A.light.min' ha) = a) :
    A.weight (A.light.max' ha) = a ∧ 1/2 < a ∧ c = (1-a)/(a^2+(1-a)^2) ∧
    1-a ∈ B.values ∧ (∀ j ∈ B.labels, 1-a ≤ B.weight j) ∧
    1-a*(1-a) ∈ B.values ∧ 1-c*(1-a) ∈ B.values ∧
    ∀ j ∈ B.labels, B.weight j ≠ 1-a → 1-min a c ≤ B.weight j := by
  have sa := h.values_range (show a ∈ A.values by simp [eA])
  have sc := h.values_range (show c ∈ A.values by simp [eA])
  have d := h.first_weights t eA hn ha hf
  obtain ⟨hh,eq,hbc⟩ := d.formula sa sc
  have hav := mul_lt_of_lt_one_left (by linarith : 0 < 1-a) sa.2
  have hcw := mul_lt_of_lt_one_left (by linarith : 0 < 1-a) sc.2
  have outside (j) (hj : j ∈ B.labels) (hne : B.weight j ≠ 1-a) :
      1-min a c ≤ B.weight j := by
    rcases h.outside t eA hn d j hj with hmem|hle
    · rw [mem_insert,mem_insert,mem_singleton] at hmem
      apply sub_le_comm.mp
      apply le_min
      · rcases hmem with he|he|he
        · exact (hne he).elim
        · linarith
        · linarith
      · rcases hmem with he|he|he
        · exact (hne he).elim
        · linarith
        · linarith
    exact hle
  refine ⟨?_,hh,eq,d.ms,?_,d.mv,d.mw,outside⟩
  · have hB : B.light.Nonempty := (h.partner ha).imp (fun _ he ↦ he.1)
    have he : A.weight (A.light.max' ha) + B.weight (B.light.max' hB) = 1 := h.endpoint ha hB false
    obtain ⟨s,v,w,d',hz⟩ := h.sort_triple t eA hn (h.swap.last_triple hB)
    obtain ⟨rfl,rfl,rfl⟩ := d.unique d' sa.1 sc.1
    have last : A.weight (A.light.max' ha) ∈ A.values := mem_image_of_mem _ (max'_mem ..)
    rw [eA,mem_insert,mem_singleton] at last
    rw [mem_insert,mem_insert,mem_singleton] at hz
    rcases last with e|e
    · exact e
    rcases hz with hb|hb|hb <;> linarith
  · intro j hj
    by_cases e : B.weight j = 1-a
    · exact e.ge
    exact le_trans (sub_le_sub_left (min_le_left a c) 1) (outside j hj e)

end Letac
