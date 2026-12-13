module

public import LetacValues.Low

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {a c s v w : ℝ} {y : ℤ}

/-- Order a difference triple by the first-die weights, keeping track
of the distinguished second label. -/
theorem uniform.sort_triple (h : uniform A B) (t : thin A B)
    (ha : A.values = {a,c}) (hn : a ≠ c)
    (ht : ∃ k j, (y,j) ∈ diagonal B A k ∧ 3 ≤ (diagonal B A k).card) :
    ∃ s v w, Opposite B a c s v w ∧ B.weight y ∈ ({s,v,w} : Finset ℝ) := by
  obtain ⟨k,j,hj,hc⟩ := ht
  let q := (y,j)
  have hq : q ∈ diagonal B A k := hj
  have hcard : 1 < ((diagonal B A k).erase q).card := by
    rw [card_erase_of_mem hq]
    omega
  obtain ⟨p,r,hp,hr,hpr⟩ := one_lt_card_iff.mp hcard
  obtain ⟨hpq,hp⟩ := mem_erase.mp hp
  obtain ⟨hrq,hr⟩ := mem_erase.mp hr
  let S := ({p.swap,q.swap,r.swap} : Finset (ℤ × ℤ))
  have hs : S ⊆ diagonal A B (-k) := insert_subset (diagonal_swap hp)
    (insert_subset (diagonal_swap hq) (singleton_subset_iff.mpr (diagonal_swap hr)))
  let f := fun d : ℤ × ℤ ↦ A.weight d.1
  have hvals : S.image f = {1,a,c} := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
      rw [← ha]
      exact h.value (mem_product.mp (mem_filter.mp (hs hd)).1).1
    · have dist := h.spread t (diagonal_swap hp) (diagonal_swap hq) (diagonal_swap hr)
        (Prod.swap_injective.ne hpq) (Prod.swap_injective.ne hpr) (Prod.swap_injective.ne hrq.symm)
      simp only [S,image_insert,image_singleton]
      rw [card_triple_eq_three_iff.mpr dist]
      exact le_trans (card_insert_le ..) (Nat.succ_le_succ (by simp [hn]))
  obtain ⟨i,hi,ei⟩ := mem_image.mp (show 1 ∈ S.image f by simp [hvals])
  obtain ⟨u,hu,eu⟩ := mem_image.mp (show a ∈ S.image f by simp [hvals])
  obtain ⟨l,hl,el⟩ := mem_image.mp (show c ∈ S.image f by simp [hvals])
  have one : (1:ℝ) ∉ ({a,c} : Finset ℝ) := ha ▸ h.ne_one
  simp only [mem_insert,mem_singleton,not_or] at one
  have hiu : i ≠ u := fun e ↦ one.1 (ei.symm.trans ((congrArg f e).trans eu))
  have hil : i ≠ l := fun e ↦ one.2 (ei.symm.trans ((congrArg f e).trans el))
  have hul : u ≠ l := fun e ↦ hn (eu.symm.trans ((congrArg f e).trans el))
  have cover : ({i,u,l} : Finset _) = S := by
    apply eq_of_subset_of_card_le (insert_subset hi (insert_subset hu (singleton_subset_iff.mpr hl)))
    rw [card_triple_eq_three_iff.mpr ⟨hiu,hil,hul⟩]
    exact le_trans (card_insert_le ..) (Nat.succ_le_succ (by simp [hrq.symm]))
  have mem : q.swap ∈ ({i,u,l} : Finset _) := by rw [cover];simp [S]
  have e := h.cross_pair t (hs hi) (hs hu) hiu
  have g := h.cross_pair t (hs hi) (hs hl) hil
  have b := h.cross_pair t (hs hu) (hs hl) hul
  obtain ⟨mi,mu,ml⟩ := h.opposite t (hs hi) (hs hu) (hs hl) hiu hil hul ei
  dsimp [f] at ei eu el
  rw [ei,eu,one_mul] at e
  rw [ei,el,one_mul] at g
  rw [eu,el] at b
  refine ⟨_,_,_,⟨mi,mu,ml,e,g,b⟩,?_⟩
  change B.weight q.swap.2 ∈ _
  simpa only [image_insert,image_singleton] using mem_image_of_mem (fun d : ℤ × ℤ ↦ B.weight d.2) mem

end Letac
