module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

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

def distinctTotals (S T : Finset ℤ) : Prop :=
  Set.InjOn (fun t : ℤ × ℤ ↦ t.1 + t.2) ↑(S ×ˢ T)

def excludes (r s : ℕ) : Prop :=
  ∀ A B : Die, uniform A B → A.light.card = r → B.light.card = s → False

theorem seven_lighter (A B : Die) (h : uniform A B)
    (hs : A.light.card + B.light.card ≤ 7) : A.fair ∧ B.fair := by sorry

theorem one_lighter (A B : Die) (h : uniform A B)
    (ha : A.light.card = 1) : 8 ≤ B.light.card := by sorry

theorem existence (S T : Finset ℤ) (hs : S.Nonempty) (ht : T.Nonempty)
    (hc : S.card + T.card ≤ 11) :
    (∃ A B : Die, A.labels = S ∧ B.labels = T ∧ uniform A B) ↔ distinctTotals S T := by sorry

theorem uniqueness (A B : Die) (hc : A.labels.card + B.labels.card ≤ 11)
    (h : uniform A B) : (∀ x ∈ A.labels, A.p x = 1 / (A.labels.card : ℝ)) ∧
      (∀ y ∈ B.labels, B.p y = 1 / (B.labels.card : ℝ)) ∧ distinctTotals A.labels B.labels := by sorry

theorem twelve_labels (A B : Die) (h : uniform A B) (ha : ¬ A.fair)
    (hle : A.labels.card ≤ B.labels.card) (hs : A.labels.card + B.labels.card = 12) :
    A.light.card + 2 = A.labels.card ∧ B.light.card + 2 = B.labels.card ∧
    ((A.labels.card = 4 ∧ B.labels.card = 8) ∨ (A.labels.card = 5 ∧ B.labels.card = 7) ∨
     (A.labels.card = 6 ∧ B.labels.card = 6)) := by sorry

theorem common_probability (A B : Die) (h : uniform A B) (a b : ℝ)
    (hA : ∀ i ∈ A.light, A.p i = a) (hB : ∀ j ∈ B.light, B.p j = b) :
    A.fair ∧ B.fair := by sorry

theorem position_splits : excludes 2 4 ∧ excludes 3 3 ∧ excludes 2 5 ∧ excludes 3 4 := by sorry

theorem single_splits : excludes 1 6 ∧ excludes 1 7 := by sorry

theorem weight_integral (A B : Die) (h : uniform A B) (x : ℤ) (hx : x ∈ A.labels) :
    IsIntegral ℤ (A.weight x) := by sorry

theorem coefficient_field (A B : Die) (h : uniform A B) (x y : ℤ) (hne : x ≠ y)
    (hs : A.light = {x,y}) (K : IntermediateField ℚ ℝ) :
    ((∀ i ∈ A.labels, A.weight i ∈ K) ∧ (∀ i ∈ B.labels, B.weight i ∈ K)) ↔
      A.weight x ∈ K ∧ A.weight y ∈ K := by sorry

theorem relative_bound (A B : Die) (h : uniform A B) (x y : ℤ) (hne : x ≠ y)
    (hs : A.light = {x,y})
    (hd : 1 < (minpoly (IntermediateField.adjoin ℚ {A.weight x}) (A.weight y)).natDegree) :
    2 * (minpoly (IntermediateField.adjoin ℚ {A.weight x}) (A.weight y)).natDegree ≤
      B.light.card := by sorry

theorem six_bound (A B : Die) (h : uniform A B) (x y : ℤ) (hne : x ≠ y)
    (hs : A.light = {x,y}) (hb : B.light.card = 6) :
    (minpoly (IntermediateField.adjoin ℚ {A.weight x}) (A.weight y)).natDegree ≤ 3 ∧
    (minpoly (IntermediateField.adjoin ℚ {A.weight y}) (A.weight x)).natDegree ≤ 3 := by sorry

theorem affine_bound (A B : Die) (h : uniform A B) (x y : ℤ) (hne : x ≠ y)
    (hs : A.light = {x,y}) (v r : ℚ) (he : A.weight y = (v:ℝ)+r*A.weight x) :
    2 * (minpoly ℚ (A.weight x)).natDegree ≤ B.light.card + 3 := by sorry

end Letac
