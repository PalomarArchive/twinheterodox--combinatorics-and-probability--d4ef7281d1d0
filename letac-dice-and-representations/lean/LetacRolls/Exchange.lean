module

public import LetacRolls.Clique

@[expose] public section
namespace Letac.Rolls
open Finset

def Score.exchanged (w : Score) : Score where
  single := w.single
  pair i j := w.pair (crossCell i j) (crossCell j i)
  symm _ _ := w.symm _ _

def linked (r : Row) (i j : ℕ) :=
  if i=j then decide (2 ≤ r.count i) else r.contains i && r.contains j

theorem linked_symm (r : Row) (i j : ℕ) : linked r i j = linked r j i := by
  by_cases h : i=j
  · rw [h]
  simp [linked,h,Ne.symm h,Bool.and_comm]

def compatible (rows : List Row) : Graph where
  edge i j := rows.any (fun r ↦ linked r (crossCell i j) (crossCell j i))
  symm i j := by simp_rw [linked_symm _ (crossCell i j) (crossCell j i)]

theorem link {f : Roll → ℕ} {S : Finset Roll} {p q : Roll}
    (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
    linked (types f S) (f p) (f q) = true := by
  have h₁ := List.perm_cons_erase (mem_toList.mpr hp)
  have h₂ := List.perm_cons_erase ((List.mem_erase_of_ne hne.symm).mpr (mem_toList.mpr hq))
  have h := (types_perm f S).trans ((h₁.trans (h₂.cons p)).map f)
  by_cases he : f p = f q
  · rw [linked,ite_eq_left he,h.count_eq]
    simp [he]
  simp [linked,he,mem_types.mpr ⟨_,hp,rfl⟩,mem_types.mpr ⟨_,hq,rfl⟩]

variable {A B : Die} {a : ℝ} {c d p : Expr}

theorem Alphabet.compatible_diff (_t : Alphabet B a c d) (_s : Small A B a)
    {rs : List Row} (valid : Listed A B a c rs) (k : ℤ) :
    (compatible rs).clique (types (cell A B a c) (diagonal A B k)) := by
  apply ((compatible _).transport (types_perm _ _)).mpr
  rw [Graph.clique,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (nodup_toList _)
  rintro ⟨i,j⟩ ⟨u,v⟩ h₁ h₂ hn
  obtain ⟨hi,hj,he⟩ := mem_diagonal.mp (mem_toList.mp h₁)
  obtain ⟨hu,hv,hf⟩ := mem_diagonal.mp (mem_toList.mp h₂)
  have h₃ : (i,v) ∈ pairs A B (i+v) := mem_pairs.mpr ⟨hi,hv,rfl⟩
  have h₄ : (u,j) ∈ pairs A B (i+v) := mem_pairs.mpr ⟨hu,hj,by omega⟩
  have h₅ : (i,v) ≠ (u,j) := fun eq ↦ hn (Prod.ext (Prod.mk.inj eq).1 (Prod.mk.inj eq).2.symm)
  simp only [compatible,cross_cell]
  exact List.any_eq_true.mpr ⟨_,valid (show (pairs A B (i+v)).Nonempty from ⟨_,h₃⟩),
    link h₃ h₄ h₅⟩

theorem Alphabet.nonpos (t : Alphabet B a c d) (s : Small A B a)
    {rs : List Row} (valid : Listed A B a c rs) {w : Score} (hc : (compatible rs).scan w.exchanged (cells d) [])
    (k : ℤ) : w.exchanged.total (types (cell A B a c) (diagonal A B k)) ≤ 0 := by
  refine ((compatible _).unbounded w.exchanged hc (t.compatible_diff s valid k) ?_).1
  intro u hu
  obtain ⟨⟨i,j⟩,hm,rfl⟩ := mem_types.mp hu
  obtain ⟨hi,hj,_⟩ := mem_diagonal.mp hm
  exact (t.entry_at s hi hj).1

end Letac.Rolls
