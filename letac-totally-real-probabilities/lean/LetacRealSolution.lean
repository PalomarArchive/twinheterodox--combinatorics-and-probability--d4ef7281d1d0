module

public import LetacReal

@[expose] public section
noncomputable section
namespace Letac
open Finset

theorem totally_real_fair (A B : Die) (h : uniform A B)
    (ht : (∀ i ∈ A.labels, totallyReal (A.p i)) ∨ (∀ j ∈ B.labels, totallyReal (B.p j))) :
    A.fair ∧ B.fair :=
  h.totally_real ht

theorem golden_exclusion (A B : Die) (h : uniform A B)
    (ha : A.values = {(Real.sqrt 5 - 1)/2}) : False :=
  h.no_gold ha

theorem four_submaximal (A B : Die) (h : uniform A B) (x : ℤ) (hx : A.light={x}) :
    4 ≤ B.values.card :=
  h.four_required hx

theorem difference_count (A B : Die) (h : uniform A B) (hu : ¬ A.fair ∨ ¬ B.fair) :
    (sums A B).card < (diffs A B).card :=
  h.count hu

theorem weighted_identity (A B : Die) (h : uniform A B) :
    (∑ k ∈ diffs A B, diffMass A B k) = (sums A B).card ∧
    (∑ k ∈ diffs A B, (diffMass A B k)^2) = (sums A B).card :=
  h.energy

theorem probability_algebraic (A B : Die) (h : uniform A B) (x : ℤ) (hx : x ∈ A.labels) :
    IsAlgebraic ℚ (A.p x) :=
  h.algebraic hx

theorem real_differences (A B : Die) (h : uniform A B)
    (ht : ∀ k ∈ diffs A B, totallyReal (diffMass A B k)) : A.fair ∧ B.fair :=
  h.real_differences ht

theorem progression_bound (S T : Finset ℤ) (h : regularFibers S T) :
    ((S ×ˢ T).image (fun p ↦ p.1-p.2)).card ≤
      ((S ×ˢ T).image (fun p ↦ p.1+p.2)).card :=
  Adjacent.bound h

theorem progression_fair (A B : Die) (h : uniform A B)
    (ht : regularFibers A.labels B.labels) : A.fair ∧ B.fair :=
  h.progressions ht

end Letac
