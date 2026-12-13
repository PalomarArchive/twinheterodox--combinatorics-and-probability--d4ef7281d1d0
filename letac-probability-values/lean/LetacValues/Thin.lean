module

public import LetacValues.Partner
public import LetacValues.Difference

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die}

/-- The triple through the first lighter label has to contain a maximal
label on the first side. The complementary endpoint weight on the other
side then rules out a list of three or fewer lighter weights. -/
theorem uniform.four_values (h : uniform A B) (t : thin A B)
    (ha : A.values.card = 2) : 4 ≤ B.values.card := by
  have h₁ : A.light.Nonempty := by
    by_contra hn
    simp [Die.values,not_nonempty_iff_eq_empty.mp hn] at ha
  have h₂ : B.light.Nonempty := (h.partner h₁).imp (fun _ he ↦ he.1)
  by_contra! hb
  obtain ⟨k,j,hq,hc⟩ := h.triple h₁
  let q := (A.light.min' h₁,j)
  have hq' : q ∈ diagonal A B k := hq
  have hcard : 1 < ((diagonal A B k).erase q).card := by
    rw [card_erase_of_mem hq']
    omega
  obtain ⟨p,r,hp,hr,hpr⟩ := one_lt_card_iff.mp hcard
  obtain ⟨hpq,hp⟩ := mem_erase.mp hp
  obtain ⟨hrq,hr⟩ := mem_erase.mp hr
  have e : A.weight q.1 + B.weight (B.light.min' h₂) = 1 := h.endpoint h₁ h₂ true
  have ep : 1-A.weight q.1 ∈ B.values := by
    rw [show 1-A.weight q.1 = B.weight (B.light.min' h₂) by linarith]
    exact mem_image_of_mem _ (min'_mem ..)
  by_cases up : A.weight p.1 = 1
  · exact h.bad_triple t hp hq' hr hpq hpr hrq.symm up ha (by omega) ep
  by_cases ur : A.weight r.1 = 1
  · exact h.bad_triple t hr hq' hp hrq hpr.symm hpq.symm ur ha (by omega) ep
  have mp := (mem_insert.mp (h.value (mem_product.mp (mem_filter.mp hp).1).1)).resolve_left up
  have mr := (mem_insert.mp (h.value (mem_product.mp (mem_filter.mp hr).1).1)).resolve_left ur
  have mq : A.weight q.1 ∈ A.values := mem_image_of_mem _ (min'_mem _ h₁)
  have ht : 2 < A.values.card := two_lt_card_iff.mpr
    ⟨_,_,_,mp,mq,mr,h.spread t hp hq' hr hpq hpr hrq.symm⟩
  omega

/-- The three conclusions for sums with at most two representations. -/
theorem thin_conclusions (h : uniform A B) (t : thin A B) (h₀ : ¬ A.fair ∨ ¬ B.fair) :
    ((A.labels ×ˢ B.labels).image (fun p ↦ p.1+p.2)).card <
      ((A.labels ×ˢ B.labels).image (fun p ↦ p.1-p.2)).card ∧
    2 ≤ A.values.card ∧ 2 ≤ B.values.card ∧
    (A.values.card = 2 → 4 ≤ B.values.card) ∧
    (B.values.card = 2 → 4 ≤ A.values.card) := by
  have ha : ¬ A.fair := h₀.elim id (mt h.fair_iff.mp)
  have hb : ¬ B.fair := mt h.fair_iff.mpr ha
  exact ⟨h.more_differences ha t, h.two_lighter_values t ha, h.swap.two_lighter_values t.swap hb,
    h.four_values t, h.swap.four_values t.swap⟩

end Letac
