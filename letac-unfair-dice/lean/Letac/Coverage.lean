module

public import Letac.Ordering

@[expose] public section
noncomputable section
namespace Letac.Packed
open Finset

variable {n l : ℕ} {A B : Die} {x : ℤ} {hb : B.light.Nonempty}

namespace Ordering
variable (o : Ordering B hb n)

theorem locate (h : uniform A B) (ha : A.light = {x}) (hx : x ∈ A.light) :
    ∃ l ≤ n, selection (o.data h hx) l := by
  rcases h.forced_inside ha hb with ⟨u,hu,he⟩|he
  · obtain ⟨i,hi,hf⟩ := o.onto u hu
    exact ⟨i,hi.le,Or.inr ⟨hi,by simp [data,hi,hf,he]⟩⟩
  · have hA : A.light.Nonempty := ha.symm ▸ singleton_nonempty _
    have ht := h.endpoint hA hb true
    rw [show extreme true A.light hA = x from mem_singleton.mp (ha ▸ extreme_mem ..)] at ht
    change A.weight x+B.weight (B.light.min' hb) = 1 at ht
    refine ⟨n,le_rfl,Or.inl ⟨rfl,?_⟩⟩
    change 2 * A.weight x = 1
    linarith

theorem extra (h : uniform A B) (ha : A.light = {x}) (hx : x ∈ A.light)
    (hn : n ≤ 5) (hl : selection (o.data h hx) l) {i : ℕ} (hi : i < n)
    (K M : Finset ℤ)
    (hk : K = participants A B x (B.light.min' hb))
    (hm : M = participants A B x (o.atIndex i)) :
    let xs := alternatives n l i (o.indices K) (o.indices M)
    xs = [] ∨ ∃ z ∈ xs, Zero (o.data h hx).basis z := by
  unfold alternatives
  split
  · rename_i e
    simp only [Bool.and_eq_true,bne_iff_ne,List.any_eq_true,List.contains_iff_mem] at e
    obtain ⟨⟨_,hne⟩,j,hj,hj'⟩ := e
    obtain ⟨hl,hv⟩ := hl.resolve_left fun e ↦ hne e.1
    rw [hk] at hj
    rw [hm] at hj'
    obtain ⟨S,hs,his,he⟩ := h.shared ha hb (o.mem i hi)
      (o.index_mem.mp hj).2 (o.index_mem.mp hj').2
    have hc := o.chosen hs ⟨_,his⟩
    have hmem : o.indices S ∈ (choices n).filter (fun J ↦ J.contains i) :=
      List.mem_filter.mpr ⟨hc,List.contains_iff_mem.mpr (o.index_mem.mpr ⟨hi,his⟩)⟩
    rw [← o.total h hx hs] at he
    obtain ⟨b,hz⟩ := (o.data h hx).shared_ok hn hl hv hc he
    right
    refine ⟨_,?_,hz⟩
    rw [more,List.mem_append]
    cases b
    · exact Or.inl (List.mem_map.mpr ⟨_,hmem,rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_,hmem,rfl⟩)
  · exact Or.inl rfl

theorem sat (h : uniform A B) (ha : A.light = {x}) (hx : x ∈ A.light)
    (hn : n ≤ 5) (hl : selection (o.data h hx) l) {i : ℕ} (hi : i < n) :
    Sat (o.data h hx).basis (group n l i (o.indices (participants A B x (B.light.min' hb)))) := by
  let K := participants A B x (B.light.min' hb)
  let M := participants A B x (o.atIndex i)
  obtain ⟨hp,hs,he,hw⟩ := h.participants_eq ha hb (inside_light (o.mem i hi))
  have hc : o.indices M ∈ choices n := o.chosen hs hp
  have hne : i ∉ o.indices M := fun e ↦ he (o.index_mem.mp e).2
  have hmem : o.indices M ∈ nonempty ((List.range n).erase i) := by
    obtain ⟨hl',ht⟩ := List.mem_filter.mp hc
    have hlist := (List.mem_sublists.mp hl').erase i
    rw [List.erase_of_not_mem hne] at hlist
    exact List.mem_filter.mpr ⟨List.mem_sublists.mpr hlist,ht⟩
  refine ⟨(interior n l i (o.indices M),alternatives n l i (o.indices K) (o.indices M)),
    List.mem_map.mpr ⟨_,hmem,rfl⟩,?_,o.extra h ha hx hn hl hi K M rfl rfl⟩
  apply (o.data h hx).interior_ok hn hl hi hc
  rw [o.total h hx hs]
  simpa only [data,hi,ite_true] using hw

end Ordering

def Covered (n : ℕ) : Prop := ∀ l ≤ n, ∀ K ∈ choices n, impossible n l K

theorem single_exclusion (hn : n ≤ 5) (all : Covered n) : excludes 1 (n+2) := by
  intro A B h ha hc
  obtain ⟨x,ha⟩ := card_eq_one.mp ha
  have hx : x ∈ A.light := by simp [ha]
  have hb : B.light.Nonempty := card_pos.mp (by omega)
  have hA : A.light.Nonempty := ⟨x,hx⟩
  have := inside_size hb (by omega)
  let o : Ordering B hb n := orderLabels (by omega)
  let D := o.data h hx
  obtain ⟨l,hl,hsel⟩ := o.locate h ha hx
  obtain ⟨hp,hs,_,hw⟩ := h.participants_eq ha hb (min'_mem _ hb)
  have hk := o.chosen hs hp
  apply all l hl _ hk D.basis (D.start_ok hn hsel)
  · apply D.lower_ok hn hsel hk
    have ht := h.endpoint hA hb true
    rw [show extreme true A.light hA = x from mem_singleton.mp (ha ▸ extreme_mem ..)] at ht
    change A.weight x+B.weight (B.light.min' hb) = 1 at ht
    change A.weight x * (1-A.weight x) + (o.data h hx).weight _ = 1
    rw [o.total h hx hs,show 1-A.weight x = B.weight (B.light.min' hb) by linarith]
    exact hw
  · exact fun i hi ↦ o.sat h ha hx hn hsel hi

end Letac.Packed
