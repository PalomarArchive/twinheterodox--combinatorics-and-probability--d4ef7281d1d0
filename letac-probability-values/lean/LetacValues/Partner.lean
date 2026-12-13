module

public import LetacValues.Exclude

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {a c s v w i j : ℝ}

theorem uniform.attains (h : uniform A B) (hi : i ∈ insert 1 A.values) :
    ∃ x ∈ A.labels, A.weight x = i := by
  rcases mem_insert.mp hi with rfl|hl
  · exact ⟨_,min'_mem _ A.nonempty,h.unit (min'_mem ..) (h.maximal (least A B)).1⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
  exact ⟨x,(mem_filter.mp hx).1,rfl⟩

theorem uniform.fits (h : uniform A B) (t : thin A B) (ha : A.values = {a,c})
    (hb : B.values = {s,v,w}) (hi : i ∈ insert 1 A.values)
    (hj : j ∈ insert 1 B.values) (hlt : i*j < 1) : Fits a c s v w (i*j) := by
  obtain ⟨x,hx,rfl⟩ := h.attains hi
  obtain ⟨y,hy,rfl⟩ := h.swap.attains hj
  have hm : (x,y) ∈ pairs A B (x+y) := mem_pairs.mpr ⟨hx,hy,rfl⟩
  have : ∃ p ∈ pairs A B (x+y), (x,y) ≠ p := by
    by_contra! hn
    have eq : pairs A B (x+y) = {(x,y)} := by
      exact eq_singleton_iff_unique_mem.mpr ⟨hm,fun p hp ↦ (hn p hp).symm⟩
    have un := h.maximal eq
    rw [h.unit hx un.1,h.swap.unit hy un.2,one_mul] at hlt
    exact (lt_irrefl _) hlt
  obtain ⟨⟨u,z⟩,hp,hn⟩ := this
  obtain ⟨hu,hz,_⟩ := mem_pairs.mp hp
  have hsum : A.weight x * B.weight y + A.weight u * B.weight z = 1 := h.sum_pair t hm hp hn
  have h₁ := h.value hu
  have h₂ := h.swap.value hz
  rw [ha] at h₁
  rw [hb] at h₂
  exact ⟨_,h₁,_,h₂,hsum,fun e ↦ h.not_half hx hy (by rwa [← e] at hsum)⟩

theorem uniform.bad_triple (h : uniform A B) (t : thin A B)
    {k : ℤ} {p q r : ℤ × ℤ}
    (hp : p ∈ diagonal A B k) (hq : q ∈ diagonal A B k) (hr : r ∈ diagonal A B k)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (u : A.weight p.1 = 1)
    (ha : A.values.card = 2) (hb : B.values.card ≤ 3)
    (ep : 1-A.weight q.1 ∈ B.values) : False := by
  obtain ⟨d₁,d₂,d₃⟩ := h.spread t hp hq hr hpq hpr hqr
  rw [u] at d₁ d₂
  have ma := (mem_insert.mp (h.value (mem_product.mp (mem_filter.mp hq).1).1)).resolve_left d₁.symm
  have mc := (mem_insert.mp (h.value (mem_product.mp (mem_filter.mp hr).1).1)).resolve_left d₂.symm
  have eA : A.values = {A.weight q.1,A.weight r.1} :=
    (eq_of_subset_of_card_le (insert_subset ma (singleton_subset_iff.mpr mc))
      (by simp [ha,d₃])).symm
  obtain ⟨ms,mv,mw⟩ := h.opposite t hp hq hr hpq hpr hqr u
  have d : B.weight p.2 ≠ B.weight q.2 ∧ B.weight p.2 ≠ B.weight r.2 ∧
      B.weight q.2 ≠ B.weight r.2 := h.swap.spread t.swap (diagonal_swap hp) (diagonal_swap hq) (diagonal_swap hr)
    (Prod.swap_injective.ne hpq) (Prod.swap_injective.ne hpr) (Prod.swap_injective.ne hqr)
  have eB : B.values = {B.weight p.2,B.weight q.2,B.weight r.2} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ms
      (insert_subset mv (singleton_subset_iff.mpr mw)))
    rw [card_triple_eq_three_iff.mpr d]
    exact hb
  rw [eB,mem_insert,mem_insert,mem_singleton] at ep
  have e := h.cross_pair t hp hq hpq
  have f := h.cross_pair t hp hr hpr
  rw [u,one_mul] at e f
  have sa := h.values_range ma
  have sc := h.values_range mc
  have ss := h.swap.values_range ms
  have sv := h.swap.values_range mv
  have sw := h.swap.values_range mw
  refine no_fit sa sc d₃ e f (h.cross_pair t hq hr hqr) ep ?_ ?_ ?_
  · simpa only [one_mul] using h.fits t eA eB (mem_insert_self 1 A.values)
      (mem_insert_of_mem ms) (by simpa using ss.2)
  · exact h.fits t eA eB (mem_insert_of_mem ma) (mem_insert_of_mem mv)
      ((mul_lt_of_lt_one_left sv.1 sa.2).trans sv.2)
  · exact h.fits t eA eB (mem_insert_of_mem mc) (mem_insert_of_mem mw)
      ((mul_lt_of_lt_one_left sw.1 sc.2).trans sw.2)

end Letac
