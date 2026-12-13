module

public import LetacValues.Sort

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {a c s v w : ℝ}

theorem uniform.outside (h : uniform A B) (t : thin A B)
    (eA : A.values = {a,c}) (hn : a ≠ c) (d : Opposite B a c s v w)
    (j : ℤ) (hj : j ∈ B.labels) :
    B.weight j ∈ ({s,v,w} : Finset ℝ) ∨ 1-min a c ≤ B.weight j := by
  have ma : a ∈ A.values := by simp [eA]
  have mc : c ∈ A.values := by simp [eA]
  have ha := (h.values_range ma).1
  have hc := (h.values_range mc).1
  have hm : min a c ∈ A.values := (min_choice a c).elim (fun e ↦ e.symm ▸ ma) (fun e ↦ e.symm ▸ mc)
  obtain ⟨m,hm',em⟩ := mem_image.mp hm
  by_cases hb : 1-min a c ≤ B.weight j
  · exact Or.inr hb
  have hl : j ∈ B.light := by
    by_contra he
    rw [h.swap.unit hj he] at hb
    linarith [lt_min ha hc]
  have hx := h.swap.low_triple t.swap hl (mem_filter.mp hm').1 (by linarith)
  obtain ⟨_,_,_,d',hz⟩ := h.sort_triple t eA hn hx
  obtain ⟨rfl,rfl,rfl⟩ := d.unique d' ha hc
  exact Or.inl hz

/-- A lighter label paired with a unit needs exactly one other product. -/
theorem uniform.residual (h : uniform A B) (t : thin A B) (hc : c ∈ A.values) :
    ∃ i ∈ A.labels, ∃ j ∈ B.labels, c + A.weight i * B.weight j = 1 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  obtain ⟨y,hy,ey⟩ := h.swap.attains (mem_insert_self 1 B.values)
  obtain ⟨u,v,ht,hn⟩ := h.competitor hx hy
  obtain ⟨hu,hv,_⟩ := mem_pairs.mp ht
  have hp : (x,y) ∈ pairs A B (x+y) := mem_pairs.mpr ⟨(mem_filter.mp hx).1,hy,rfl⟩
  have he : A.weight x*B.weight y + A.weight u*B.weight v = 1 := h.sum_pair t hp ht hn.symm
  rw [ey,mul_one] at he
  exact ⟨u,hu,v,hv,he⟩

end Letac
