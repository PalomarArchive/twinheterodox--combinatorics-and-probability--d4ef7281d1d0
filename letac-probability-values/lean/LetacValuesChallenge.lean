module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Analysis.Real.Sqrt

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

def thin (A B : Die) : Prop := ∀ k, (pairs A B k).card ≤ 2


def diagonal (A B : Die) (k : ℤ) :=
  (A.labels ×ˢ B.labels).filter fun t ↦ t.1-t.2=k

def Steps.closed (D Y : Finset ℤ) : Prop :=
  ∀ z d e, d ∈ D → e ∈ D → d ≠ e → z-d ∈ Y → z-e ∈ Y → z ∈ Y

def Steps.edge (D Y : Finset ℤ) (i j : ℤ) := i ∈ Y ∧ j ∈ Y ∧ j-i ∈ D

theorem two_probabilities (A B : Die) (h : uniform A B)
    (ha : (A.labels.image A.p).card ≤ 2) (hb : (B.labels.image B.p).card ≤ 2) :
    A.fair ∧ B.fair := by sorry

theorem algebraic_integer (A B : Die) (h : uniform A B) (x : ℤ) (hx : x ∈ A.labels) :
    IsIntegral ℤ (A.weight x) := by sorry

theorem one_exception (A B : Die) (h : uniform A B) (x : ℤ) (hx : A.light = {x}) :
    IsAlgebraic ℚ (A.weight x) ∧
    max 3 (2 * (minpoly ℚ (A.weight x)).natDegree - 2) ≤ B.values.card := by sorry

theorem golden_ratio (A B : Die) (h : uniform A B) (x : ℤ)
    (hx : A.light = {x}) (hc : B.values.card = 3) :
    A.weight x = (Real.sqrt 5 - 1)/2 ∧
    B.values = {A.weight x, (A.weight x)^2, (A.weight x)^3} := by sorry

theorem two_representations (A B : Die) (h : uniform A B) (t : thin A B)
    (h₀ : ¬ A.fair ∨ ¬ B.fair) :
    ((A.labels ×ˢ B.labels).image (fun p ↦ p.1+p.2)).card <
      ((A.labels ×ˢ B.labels).image (fun p ↦ p.1-p.2)).card ∧
    2 ≤ A.values.card ∧ 2 ≤ B.values.card ∧
    (A.values.card = 2 → 4 ≤ B.values.card) ∧
    (B.values.card = 2 → 4 ≤ A.values.card) := by sorry

theorem minimum_weight (A B : Die) (h : uniform A B) (x y : ℤ)
    (hx : A.light = {x}) (hy : y ∈ B.labels)
    (hm : ∀ j ∈ B.labels, B.weight y ≤ B.weight j) :
    B.weight y < 1/(2+A.weight x) ∧ B.weight y < Real.sqrt 2 - 1 := by sorry

theorem thin_weights (A B : Die) (h : uniform A B) (t : thin A B) (a c : ℝ)
    (eA : A.values = {a,c}) (hn : a ≠ c) (ha : A.light.Nonempty)
    (hf : A.weight (A.light.min' ha) = a) :
    A.weight (A.light.max' ha) = a ∧ 1/2 < a ∧ c = (1-a)/(a^2+(1-a)^2) ∧
    1-a ∈ B.values ∧ (∀ j ∈ B.labels, 1-a ≤ B.weight j) ∧
    1-a*(1-a) ∈ B.values ∧ 1-c*(1-a) ∈ B.values ∧
    ∀ j ∈ B.labels, B.weight j ≠ 1-a → 1-min a c ≤ B.weight j := by sorry

theorem directed_cycle (D Y : Finset ℤ) (cl : Steps.closed D Y)
    (pre : ∀ y ∈ Y, ∃ d ∈ D, y-d ∈ Y) (x : ℤ) (hx : x ∈ Y) :
    Relation.TransGen (Steps.edge D Y) x x := by sorry

theorem predecessor_sums (B : Die) (a b : ℝ) (S T : Finset ℤ)
    (ha : 0 < a ∧ a < 1) (hi : IsIntegral ℤ a) (hab : a+b=1)
    (hs : ∀ i ∈ S, B.weight i = a ∨ B.weight i = b)
    (ht : ∀ i ∈ T, B.weight i = a ∨ B.weight i = b)
    (e : a*a + ∑ i ∈ S, B.weight i = 1)
    (f : a*b + ∑ i ∈ T, B.weight i = 1) :
    a^2=b ∧ a = (Real.sqrt 5-1)/2 := by sorry

theorem triple_count (A B : Die) (h : uniform A B) (t : thin A B) :
    (∀ k, (diagonal A B k).card ≤ 3) ∧
    ((A.labels ×ˢ B.labels).image (fun p ↦ p.1-p.2)).card =
      ((A.labels ×ˢ B.labels).image (fun p ↦ p.1+p.2)).card +
      (((A.labels ×ˢ B.labels).image (fun p ↦ p.1-p.2)).filter
        (fun k ↦ (diagonal A B k).card=3)).card := by sorry

end Letac
