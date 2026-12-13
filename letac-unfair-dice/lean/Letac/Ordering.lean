module

public import Letac.Validity
public import Letac.Shared

@[expose] public section
noncomputable section
namespace Letac.Packed
open Finset

/-- Index the interior labels by weight. Equal weights retain distinct indices. -/
structure Ordering (B : Die) (hb : B.light.Nonempty) (n : ℕ) where
  atIndex : ℕ → ℤ
  mem : ∀ i < n, atIndex i ∈ inside B hb
  onto : ∀ x ∈ inside B hb, ∃ i < n, atIndex i = x
  inj : ∀ i < n, ∀ j < n, atIndex i = atIndex j → i=j
  sorted : ∀ i j, i ≤ j → j<n → B.weight (atIndex i) ≤ B.weight (atIndex j)

variable {n : ℕ} {A B : Die} {x : ℤ} {hb : B.light.Nonempty}

def orderLabels (hc : (inside B hb).card = n) : Ordering B hb n := by
  let R := fun i j ↦ decide (B.weight i ≤ B.weight j)
  let L := (inside B hb).toList.mergeSort R
  have hp : L.Perm (inside B hb).toList := List.mergeSort_perm ..
  have hl : L.length = n := hp.length_eq.trans ((length_toList _).trans hc)
  have hs : List.Pairwise (fun i j ↦ B.weight i ≤ B.weight j) L := by
    have ht : ∀ a b c, R a b = true → R b c = true → R a c = true := by
      simp only [R,decide_eq_true_eq]
      exact fun _ _ _ ↦ le_trans
    have hr : ∀ a b, (R a b || R b a) = true := by
      simp only [R,Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ ↦ le_total _ _
    exact (List.pairwise_mergeSort ht hr _).imp (fun e ↦ of_decide_eq_true e)
  let f := fun i : ℕ ↦ L[i]?.getD 0
  have he (i) (hi : i < n) : f i = L[i]'(by omega) := by
    unfold f
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  refine ⟨f,?_,?_,?_,?_⟩
  · intro i hi
    rw [he i hi]
    exact mem_toList.mp (hp.mem_iff.mp (List.getElem_mem _))
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (hp.mem_iff.mpr (mem_toList.mpr ha))
    exact ⟨i,by omega,he _ (by omega)⟩
  · intro i hi j hj e
    rw [he i hi,he j hj] at e
    exact (hp.nodup_iff.mpr (nodup_toList _)).getElem_inj_iff.mp e
  · intro i j hij hj
    rcases hij.eq_or_lt with rfl|e
    · exact le_rfl
    · rw [he i (by omega),he j hj]
      exact List.pairwise_iff_getElem.mp hs _ _ _ _ e

namespace Ordering
variable (o : Ordering B hb n)

def indices (S : Finset ℤ) : List ℕ :=
  (List.range n).filter (fun i ↦ decide (o.atIndex i ∈ S))

theorem index_mem {S : Finset ℤ} {i : ℕ} :
    i ∈ o.indices S ↔ i<n ∧ o.atIndex i ∈ S := by simp [indices]

theorem chosen {S : Finset ℤ} (hs : S ⊆ inside B hb) (hp : S.Nonempty) :
    o.indices S ∈ choices n := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨i,hi,he⟩ := o.onto x (hs hx)
  have hm := (o.index_mem (S := S)).mpr ⟨hi,he.symm ▸ hx⟩
  refine List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist,?_⟩
  cases eq : o.indices S with
  | nil => simp [eq] at hm
  | cons => rfl

def data (h : uniform A B) (hx : x ∈ A.light) : Data n where
  a := A.weight x
  ha := h.fraction hx
  d i := if i < n then B.weight (o.atIndex i) else 1
  pos i hi := by simpa [hi] using (h.swap.fraction (inside_light (o.mem i hi))).1
  small i hi := by simpa [hi] using (h.swap.fraction (inside_light (o.mem i hi))).2
  sorted i j hij hj := by simpa [hj,hij.trans_lt hj] using o.sorted i j hij hj
  last := by simp

theorem total (h : uniform A B) (hx : x ∈ A.light) {S : Finset ℤ}
    (hs : S ⊆ inside B hb) : (o.data h hx).weight (o.indices S) = ∑ j ∈ S, B.weight j := by
  have hn : (o.indices S).Nodup := List.nodup_range.filter _
  rw [Data.weight,← List.sum_toFinset _ hn]
  refine sum_bij (fun i _ ↦ o.atIndex i) ?_ ?_ ?_ ?_
  · intro i hi
    exact (o.index_mem.mp (List.mem_toFinset.mp hi)).2
  · intro i hi j hj
    exact o.inj i (o.index_mem.mp (List.mem_toFinset.mp hi)).1 j
      (o.index_mem.mp (List.mem_toFinset.mp hj)).1
  · intro j hj
    obtain ⟨i,hi,he⟩ := o.onto j (hs hj)
    exact ⟨i,List.mem_toFinset.mpr (o.index_mem.mpr ⟨hi,he.symm ▸ hj⟩),he⟩
  · intro i hi
    simp [data,(o.index_mem.mp (List.mem_toFinset.mp hi)).1]

end Ordering
end Letac.Packed
