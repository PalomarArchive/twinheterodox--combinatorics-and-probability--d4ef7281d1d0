module

public import LetacValues

@[expose] public section
noncomputable section
namespace Letac
open Finset

theorem two_probabilities (A B : Die) (h : uniform A B)
    (ha : (A.labels.image A.p).card ≤ 2) (hb : (B.labels.image B.p).card ≤ 2) :
    A.fair ∧ B.fair :=
  h.two_values ha hb

theorem algebraic_integer (A B : Die) (h : uniform A B) (x : ℤ) (hx : x ∈ A.labels) :
    IsIntegral ℤ (A.weight x) :=
  h.integral hx

theorem one_exception (A B : Die) (h : uniform A B) (x : ℤ) (hx : A.light = {x}) :
    IsAlgebraic ℚ (A.weight x) ∧
    max 3 (2 * (minpoly ℚ (A.weight x)).natDegree - 2) ≤ B.values.card := by
  have hm : x ∈ A.light := by simp [hx]
  have hi : IsIntegral ℚ (A.weight x) := (h.integral (mem_filter.mp hm).1).tower_top
  exact ⟨hi.isAlgebraic,max_le (h.three_values hx) (h.degree_bound hx)⟩

theorem golden_ratio (A B : Die) (h : uniform A B) (x : ℤ)
    (hx : A.light = {x}) (hc : B.values.card = 3) :
    A.weight x = (Real.sqrt 5 - 1)/2 ∧
    B.values = {A.weight x, (A.weight x)^2, (A.weight x)^3} :=
  h.golden hx hc

theorem two_representations (A B : Die) (h : uniform A B) (t : thin A B)
    (h₀ : ¬ A.fair ∨ ¬ B.fair) :
    ((A.labels ×ˢ B.labels).image (fun p ↦ p.1+p.2)).card <
      ((A.labels ×ˢ B.labels).image (fun p ↦ p.1-p.2)).card ∧
    2 ≤ A.values.card ∧ 2 ≤ B.values.card ∧
    (A.values.card = 2 → 4 ≤ B.values.card) ∧
    (B.values.card = 2 → 4 ≤ A.values.card) :=
  thin_conclusions h t h₀

theorem minimum_weight (A B : Die) (h : uniform A B) (x y : ℤ)
    (hx : A.light = {x}) (hy : y ∈ B.labels)
    (hm : ∀ j ∈ B.labels, B.weight y ≤ B.weight j) :
    B.weight y < 1/(2+A.weight x) ∧ B.weight y < Real.sqrt 2 - 1 :=
  h.minimum_weight hx hy hm

theorem thin_weights (A B : Die) (h : uniform A B) (t : thin A B) (a c : ℝ)
    (eA : A.values = {a,c}) (hn : a ≠ c) (ha : A.light.Nonempty)
    (hf : A.weight (A.light.min' ha) = a) :
    A.weight (A.light.max' ha) = a ∧ 1/2 < a ∧ c = (1-a)/(a^2+(1-a)^2) ∧
    1-a ∈ B.values ∧ (∀ j ∈ B.labels, 1-a ≤ B.weight j) ∧
    1-a*(1-a) ∈ B.values ∧ 1-c*(1-a) ∈ B.values ∧
    ∀ j ∈ B.labels, B.weight j ≠ 1-a → 1-min a c ≤ B.weight j :=
  h.thin_weights t eA hn ha hf

theorem directed_cycle (D Y : Finset ℤ) (cl : Steps.closed D Y)
    (pre : ∀ y ∈ Y, ∃ d ∈ D, y-d ∈ Y) (x : ℤ) (hx : x ∈ Y) :
    Relation.TransGen (Steps.edge D Y) x x :=
  Steps.cycle cl pre hx

theorem predecessor_sums (B : Die) (a b : ℝ) (S T : Finset ℤ)
    (ha : 0 < a ∧ a < 1) (hi : IsIntegral ℤ a) (hab : a+b=1)
    (hs : ∀ i ∈ S, B.weight i = a ∨ B.weight i = b)
    (ht : ∀ i ∈ T, B.weight i = a ∨ B.weight i = b)
    (e : a*a + ∑ i ∈ S, B.weight i = 1)
    (f : a*b + ∑ i ∈ T, B.weight i = 1) :
    a^2=b ∧ a = (Real.sqrt 5-1)/2 :=
  two_rows ha hi hab hs ht e f

theorem triple_count (A B : Die) (h : uniform A B) (t : thin A B) :
    (∀ k, (diagonal A B k).card ≤ 3) ∧
    ((A.labels ×ˢ B.labels).image (fun p ↦ p.1-p.2)).card =
      ((A.labels ×ˢ B.labels).image (fun p ↦ p.1+p.2)).card +
      (((A.labels ×ˢ B.labels).image (fun p ↦ p.1-p.2)).filter
        (fun k ↦ (diagonal A B k).card=3)).card :=
  ⟨h.at_most_three t,h.exact_differences t⟩

end Letac
