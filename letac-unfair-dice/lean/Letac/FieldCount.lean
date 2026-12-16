module

public import Letac.FieldExtra

@[expose] public section
noncomputable section
namespace Letac
open Finset

namespace Fields

variable {E : Type} [Field E] [Algebra E ℝ]
variable {b : ℤ → ℝ} {t u : ℤ} {a c w r : ℝ} {j : ℕ}

variable {A B : Die} {d : Bool} {v s : ℤ} {J : ℕ}

theorem point_range {x : ℤ} (ht : 0 < t) (hx : x ∈ places d B t J) :
    ∃ k : ℤ, x = place d B k ∧ t ≤ k ∧ k ≤ J*t := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨hl,hr⟩ := mem_Icc.mp hi
  refine ⟨i*t,rfl,?_,mul_le_mul_of_nonneg_right (by exact_mod_cast hr) ht.le⟩
  simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ i by exact_mod_cast hl) ht.le

theorem count_two (h : uniform A B) (R : Relation (line d B) t u a c)
    (S : Relation (line (!d) B) v s a c)
    (hu : u < t) (hc : fixed E c) (irr : ∀ q : ℚ, c ≠ (q:ℝ))
    (hp : 0 < J) (hJ : J < (minpoly E a).natDegree) : 2 * (J+1) ≤ B.light.card := by
  have L := ray R (relative hc t u a)
  have H := ray S (relative hc v s a)
  obtain ⟨P⟩ := probe_exists hJ
  obtain ⟨Q⟩ := probe_exists (hp.trans hJ)
  have hg := gap R hu hc irr P H
  have hz : 0 < (J:ℤ)*t := mul_pos (by exact_mod_cast hp) R.ht
  have hw := R.hu
  let U := places d B t J ∪ places (!d) B v J
  have hd : Disjoint (places d B t J) (places (!d) B v J) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨k,rfl,_,hk⟩ := point_range R.ht hx
    obtain ⟨l,he,_,hl⟩ := point_range S.ht hy
    have := across k l d B he
    omega
  have h₀ : place d B u ∉ U := by
    intro e
    rcases mem_union.mp e with hl|hr
    · obtain ⟨k,he,hk,_⟩ := point_range R.ht hl
      have := same_side d B _ _ he
      omega
    · obtain ⟨k,he,_,hk⟩ := point_range S.ht hr
      have := across _ _ d B he
      omega
  have h₁ : place d B (J*t+u) ∉ insert (place d B u) U := by
    intro e
    rcases mem_insert.mp e with he|e
    · have := same_side d B _ _ he
      omega
    rcases mem_union.mp e with hl|hr
    · obtain ⟨k,he,_,hk⟩ := point_range R.ht hl
      have := same_side d B _ _ he
      omega
    · obtain ⟨k,he,_,hk⟩ := point_range S.ht hr
      have := across _ _ d B he
      omega
  have hz' : place d B u ∈ B.light := by simpa using mark_light h R hu hc irr Q
  have hs : insert (place d B (J*t+u)) (insert (place d B u) U) ⊆ B.light :=
    insert_subset (mark_light h R hu hc irr P) (insert_subset hz'
      (union_subset (L.light h hJ) (H.light h hJ)))
  have he := card_le_card hs
  rw [card_insert_of_notMem h₁,card_insert_of_notMem h₀,
      show U.card = J+J by unfold U;rw [card_union_of_disjoint hd,L.size,H.size]] at he
  omega

end Fields
end Letac
