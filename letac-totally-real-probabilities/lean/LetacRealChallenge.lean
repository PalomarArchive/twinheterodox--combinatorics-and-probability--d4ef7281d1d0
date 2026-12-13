module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
namespace Letac
open Finset

/-- The support is explicit. Values of the weight function off the support are ignored. -/
structure Die where
  labels : Finset ℤ
  nonempty : labels.Nonempty
  p : ℤ → ℝ
  pos : ∀ x ∈ labels, 0 < p x
  total : ∑ x ∈ labels, p x = 1

def Die.fair (A : Die) : Prop := ∀ x ∈ A.labels, ∀ y ∈ A.labels, A.p x = A.p y

def Die.light (A : Die) := A.labels.filter fun x ↦ ∃ y ∈ A.labels, A.p x < A.p y

def pairs (A B : Die) (k : ℤ) :=
  (A.labels ×ˢ B.labels).filter (fun t ↦ t.1+t.2 = k)

def mass (A B : Die) (k : ℤ) :=
  ∑ t ∈ pairs A B k, A.p t.1 * B.p t.2

def uniform (A B : Die) : Prop :=
  ∀ k l, (pairs A B k).Nonempty → (pairs A B l).Nonempty → mass A B k = mass A B l

def Die.weight (A : Die) (x : ℤ) := A.p x / A.p (A.labels.min' A.nonempty)

def Die.values (A : Die) := A.light.image A.weight


def diagonal (A B : Die) (k : ℤ) :=
  (A.labels ×ˢ B.labels).filter fun t ↦ t.1-t.2=k

def sums (A B : Die) := (A.labels ×ˢ B.labels).image (fun p ↦ p.1+p.2)
def diffs (A B : Die) := (A.labels ×ˢ B.labels).image (fun p ↦ p.1-p.2)

def diffMass (A B : Die) (k : ℤ) :=
  ∑ p ∈ diagonal A B k, A.weight p.1 * B.weight p.2

def totallyReal (a : ℝ) := IsAlgebraic ℚ a ∧
  ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ a) = 0 → z.im = 0

def regularFibers (S T : Finset ℤ) : Prop :=
  ∀ w : ℤ, ∃ a d : ℤ, 0 < d ∧ ∃ n : ℕ,
    (S.filter fun x ↦ x-w ∈ T) = (range n).image (fun i : ℕ ↦ a+(i:ℤ)*d)

theorem totally_real_fair (A B : Die) (h : uniform A B)
    (ht : (∀ i ∈ A.labels, totallyReal (A.p i)) ∨ (∀ j ∈ B.labels, totallyReal (B.p j))) :
    A.fair ∧ B.fair := by sorry

theorem golden_exclusion (A B : Die) (h : uniform A B)
    (ha : A.values = {(Real.sqrt 5 - 1)/2}) : False := by sorry

theorem four_submaximal (A B : Die) (h : uniform A B) (x : ℤ) (hx : A.light={x}) :
    4 ≤ B.values.card := by sorry

theorem difference_count (A B : Die) (h : uniform A B) (hu : ¬ A.fair ∨ ¬ B.fair) :
    (sums A B).card < (diffs A B).card := by sorry

theorem weighted_identity (A B : Die) (h : uniform A B) :
    (∑ k ∈ diffs A B, diffMass A B k) = (sums A B).card ∧
    (∑ k ∈ diffs A B, (diffMass A B k)^2) = (sums A B).card := by sorry

theorem probability_algebraic (A B : Die) (h : uniform A B) (x : ℤ) (hx : x ∈ A.labels) :
    IsAlgebraic ℚ (A.p x) := by sorry

theorem real_differences (A B : Die) (h : uniform A B)
    (ht : ∀ k ∈ diffs A B, totallyReal (diffMass A B k)) : A.fair ∧ B.fair := by sorry

theorem progression_bound (S T : Finset ℤ) (h : regularFibers S T) :
    ((S ×ˢ T).image (fun p ↦ p.1-p.2)).card ≤
      ((S ×ˢ T).image (fun p ↦ p.1+p.2)).card := by sorry

theorem progression_fair (A B : Die) (h : uniform A B)
    (ht : regularFibers A.labels B.labels) : A.fair ∧ B.fair := by sorry

end Letac
