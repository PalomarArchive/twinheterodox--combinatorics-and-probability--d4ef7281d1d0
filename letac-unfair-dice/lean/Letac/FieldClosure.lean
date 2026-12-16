module

public import Letac.FieldBounds

@[expose] public section
noncomputable section
namespace Letac
open Finset

namespace Fields
variable {A B : Die} {x y : ℤ}

theorem coefficients {b : ℤ → ℝ} {t u : ℤ} {a c : ℝ} (R : Relation b t u a c)
    (K : IntermediateField ℚ ℝ) (ha : a ∈ K) (hc : c ∈ K) (k : ℤ) : b k ∈ K := by
  induction k using Int.strongRec (m:=0) with
  | lt i hi => rw [R.below i hi]; exact K.zero_mem
  | ge i _ ih =>
    obtain ⟨z,hz⟩ := R.convolution i
    have he := eq_sub_of_add_eq (eq_sub_of_add_eq (eq_sub_of_add_eq hz))
    rw [he]
    refine K.sub_mem (K.sub_mem (K.sub_mem (K.intCast_mem z)
      (K.mul_mem hc (ih _ (sub_lt_self _ R.hu)))) (K.mul_mem ha (ih _ (sub_lt_self _ R.ht)))) ?_
    exact K.sum_mem fun j hj => ih _ (sub_lt_self _ (R.positive j hj))

theorem coefficient_field (A B : Die) (h : uniform A B) (x y : ℤ) (hne : x ≠ y)
    (hs : A.light = {x,y}) (K : IntermediateField ℚ ℝ) :
    ((∀ i ∈ A.labels, A.weight i ∈ K) ∧ (∀ i ∈ B.labels, B.weight i ∈ K)) ↔
      A.weight x ∈ K ∧ A.weight y ∈ K := by
  have hx : x ∈ A.light := by simp [hs]
  have hy : y ∈ A.light := by simp [hs]
  constructor
  · rintro ⟨hA,_⟩
    exact ⟨hA x (mem_filter.mp hx).1,hA y (mem_filter.mp hy).1⟩
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro i hi
      by_cases hl : i ∈ A.light
      · rw [hs,mem_insert,mem_singleton] at hl
        rcases hl with rfl|rfl
        · exact h₁
        · exact h₂
      rw [h.unit hi hl]
      exact K.one_mem
    · intro i hi
      obtain ⟨R⟩ := line_relation h hs hne true
      have he := coefficients R K h₁ h₂ (i-atEnd true B)
      simpa [line,place,Die.coeff,hi] using he

theorem six_bound (A B : Die) (h : uniform A B) (x y : ℤ) (hne : x ≠ y)
    (hs : A.light = {x,y}) (hb : B.light.card = 6) :
    (minpoly (IntermediateField.adjoin ℚ {A.weight x}) (A.weight y)).natDegree ≤ 3 ∧
    (minpoly (IntermediateField.adjoin ℚ {A.weight y}) (A.weight x)).natDegree ≤ 3 := by
  constructor
  · by_contra! hn
    have := relative_bound A B h x y hne hs (by omega)
    omega
  · by_contra! hn
    have := relative_bound A B h y x hne.symm (by rw [hs,pair_comm]) (by omega)
    omega

end Fields
end Letac
