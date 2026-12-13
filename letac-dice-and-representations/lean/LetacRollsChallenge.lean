module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Polynomial.Basic

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.PowerBasis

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


namespace Rolls
open Polynomial Matrix
open scoped Classical

def base (A : Die) := A.labels.min' A.nonempty

def weightField (A : Die) := Subfield.closure (A.weight '' (A.labels : Set ℤ))

open Submodule Module in
def dimension (A : Die) := finrank ℚ (span ℚ (A.p '' (A.labels:Set ℤ)))

def uniqueRoll (B : Die) (x y : ℤ) := pairs B B (x+y) = {(x,y),(y,x)}

def degreeOf (a : ℝ) := (minpoly ℚ a).natDegree

def classes (B : Die) := B.labels.image B.p

def classMask (B : Die) (w : ↥(classes B)) : ℚ[X] :=
  ∑ i ∈ B.labels with B.p i = w.val, (monomial (i-base B).toNat (1:ℚ))

section
variable {ι : Type} [Fintype ι]
def evaluate (V : ι → ℚ[X]) (M : Matrix ι ι ℚ) :=
  ∑ i, ∑ j, C (M i j) * V i * V j

end

def relations (B : Die) (d : ℕ) :=
  ∃ M : Fin ((d-1)*(d-2)/2) → Matrix ↥(classes B) ↥(classes B) ℚ,
    LinearIndependent ℚ M ∧ (∀ i, (M i)ᵀ = M i ∧ evaluate (classMask B) (M i) = 0) ∧
    ∃ i, (M i).rank = 3

def independentProducts (B : Die) :=
  ∀ M : Matrix ↥(classes B) ↥(classes B) ℚ,
    Mᵀ = M → evaluate (classMask B) M = 0 → M = 0

abbrev Triple := ℤ × ℤ × ℤ
abbrev Palette := Triple × Triple × Triple

def long00 : List Palette := [
  ((-3, 4, 0), (-1, 2, 0), (0, 0, 1)),
  ((-3, 5, -1), (-1, 2, 0), (1, -1, 1)),
  ((-3, 6, -3), (-1, 2, 0), (2, -3, 1)),
  ((-3, 7, -4), (-1, 3, -1), (1, -2, 1)),
  ((-2, 1, 1), (-1, 1, 1), (0, 0, 1)),
  ((-2, 1, 2), (-1, 2, 0), (0, 0, 1)),
  ((-2, 2, 0), (-1, 2, 0), (0, 0, 1)),
  ((-2, 2, 0), (-1, 2, 0), (1, -2, 1)),
  ((-2, 2, 1), (-1, 2, 0), (0, 0, 1)),
  ((-2, 2, 1), (-1, 2, 0), (1, -1, 1))]

def long01 : List Palette := [
  ((-2, 2, 2), (-1, 2, 1), (0, 0, 1)),
  ((-2, 3, -1), (-1, 2, 0), (0, 0, 1)),
  ((-2, 3, -1), (-1, 2, 0), (1, -1, 1)),
  ((-2, 3, -1), (-1, 2, 0), (2, -3, 1)),
  ((-2, 3, 0), (-1, 2, 0), (0, 0, 1)),
  ((-2, 4, -2), (-1, 2, 0), (1, -1, 1)),
  ((-2, 4, -1), (-1, 2, 0), (1, -1, 1)),
  ((-2, 5, -3), (-1, 2, 0), (2, -3, 1)),
  ((-2, 5, -3), (-1, 3, -1), (1, -2, 1)),
  ((-2, 6, -4), (-1, 4, -2), (1, -2, 1))]

def long02 : List Palette := [
  ((-1, 0, 1), (-1, 1, 1), (0, 0, 1)),
  ((-1, 0, 1), (-1, 2, 0), (1, -1, 1)),
  ((-1, 0, 1), (-1, 2, 0), (1, 0, -1)),
  ((-1, 0, 1), (-1, 2, 0), (2, -3, 1)),
  ((-1, 0, 1), (0, -1, 2), (0, 0, 1)),
  ((-1, 0, 1), (0, 0, 1), (0, 1, 0)),
  ((-1, 0, 1), (0, 0, 1), (1, -2, 1)),
  ((-1, 0, 1), (0, 0, 1), (1, -2, 2)),
  ((-1, 0, 1), (0, 0, 1), (1, -1, 1)),
  ((-1, 0, 1), (0, 0, 1), (1, 0, -1))]

def long03 : List Palette := [
  ((-1, 0, 1), (0, 1, 0), (1, 0, -1)),
  ((-1, 1, 0), (-1, 1, 1), (1, -1, 1)),
  ((-1, 1, 0), (-1, 2, 0), (1, -2, 2)),
  ((-1, 1, 0), (-1, 2, 0), (1, -1, 1)),
  ((-1, 1, 0), (-1, 2, 0), (1, 0, -1)),
  ((-1, 1, 0), (-1, 2, 1), (1, -2, 1)),
  ((-1, 1, 0), (0, 0, 1), (0, 1, 0)),
  ((-1, 1, 0), (0, 0, 1), (0, 1, -1)),
  ((-1, 1, 0), (0, 0, 1), (1, -2, 1)),
  ((-1, 1, 0), (0, 0, 1), (1, -2, 2))]

def long04 : List Palette := [
  ((-1, 1, 0), (0, 0, 1), (1, -1, 1)),
  ((-1, 1, 0), (0, 0, 1), (1, 0, -1)),
  ((-1, 1, 0), (0, 1, 0), (1, -2, 1)),
  ((-1, 1, 0), (0, 1, 0), (1, -1, 1)),
  ((-1, 1, 0), (0, 1, 0), (1, 0, -1)),
  ((-1, 1, 1), (-1, 2, 1), (0, 0, 1)),
  ((-1, 1, 1), (-1, 2, 2), (0, 0, 1)),
  ((-1, 1, 1), (0, 0, 1), (0, 0, 2)),
  ((-1, 1, 1), (0, 0, 1), (0, 1, 0)),
  ((-1, 1, 1), (0, 0, 1), (0, 1, 1))]

def long05 : List Palette := [
  ((-1, 1, 1), (0, 0, 1), (1, -2, 1)),
  ((-1, 1, 1), (0, 0, 1), (1, -2, 2)),
  ((-1, 1, 1), (0, 0, 1), (1, -1, 1)),
  ((-1, 1, 1), (0, 0, 1), (1, 0, -2)),
  ((-1, 1, 1), (0, 0, 1), (1, 0, -1)),
  ((-1, 1, 1), (0, 1, 0), (1, -1, -1)),
  ((-1, 1, 1), (0, 1, 0), (1, -1, 1)),
  ((-1, 1, 2), (-1, 2, 2), (0, 0, 1)),
  ((-1, 1, 2), (0, 0, 1), (0, 1, 1)),
  ((-1, 1, 2), (0, 1, 0), (1, -1, -1))]

def long06 : List Palette := [
  ((-1, 1, 2), (0, 1, 1), (1, -2, 0)),
  ((-1, 2, -1), (-1, 2, 0), (1, -2, 2)),
  ((-1, 2, -1), (-1, 3, -1), (0, 0, 1)),
  ((-1, 2, -1), (-1, 4, -2), (0, 0, 1)),
  ((-1, 2, -1), (0, 0, 1), (0, 1, 0)),
  ((-1, 2, -1), (0, 0, 1), (0, 2, -2)),
  ((-1, 2, -1), (0, 0, 1), (0, 2, -1)),
  ((-1, 2, -1), (0, 0, 1), (1, -2, 1)),
  ((-1, 2, -1), (0, 0, 1), (1, -2, 2)),
  ((-1, 2, -1), (0, 0, 1), (1, -1, 1))]

def long07 : List Palette := [
  ((-1, 2, -1), (0, 0, 1), (1, 0, -2)),
  ((-1, 2, -1), (0, 0, 1), (1, 0, -1)),
  ((-1, 2, -1), (0, 1, 0), (0, 1, -1)),
  ((-1, 2, -1), (0, 1, 0), (1, -1, 1)),
  ((-1, 2, -1), (0, 1, -1), (1, -2, 2)),
  ((-1, 2, -1), (1, -1, 1), (0, 1, -1)),
  ((-1, 2, -1), (0, 1, 1), (1, -2, 1)),
  ((-1, 2, -1), (1, -2, 1), (1, -1, 1)),
  ((-1, 2, -1), (1, -2, 2), (1, -1, 1)),
  ((-1, 2, 0), (-1, 4, 0), (0, 0, 1))]

def long08 : List Palette := [
  ((-1, 2, 0), (0, 0, 1), (0, 1, 1)),
  ((-1, 2, 0), (0, 0, 1), (0, 2, 0)),
  ((-1, 2, 0), (0, 0, 1), (0, 2, -1)),
  ((-1, 2, 0), (0, 0, 1), (1, -2, 0)),
  ((-1, 2, 0), (0, 0, 1), (1, -2, 1)),
  ((-1, 2, 0), (0, 0, 1), (1, -2, 2)),
  ((-1, 2, 0), (0, 0, 1), (1, -1, 1)),
  ((-1, 2, 0), (0, 1, 0), (1, -1, 1)),
  ((-1, 2, 0), (0, 1, 1), (1, -2, 0)),
  ((-1, 2, 0), (0, 1, 1), (1, -1, 1))]

def long09 : List Palette := [
  ((-1, 2, 1), (0, 0, 1), (0, 1, 1)),
  ((-1, 2, 1), (0, 0, 1), (0, 2, 1)),
  ((-1, 2, 1), (0, 1, 1), (1, -2, 0)),
  ((-1, 2, 2), (0, 0, 1), (0, 2, 1)),
  ((-1, 2, 2), (0, 1, 1), (1, -2, 0)),
  ((-1, 2, 3), (0, 1, 1), (1, -2, 0)),
  ((-1, 3, -2), (-1, 3, 0), (1, -2, 1)),
  ((-1, 3, -2), (-1, 3, -1), (1, -1, 1)),
  ((-1, 3, -2), (-1, 4, 0), (1, -2, 1)),
  ((-1, 3, -2), (-1, 4, -2), (1, -1, 1))]

def long10 : List Palette := [
  ((-1, 3, -2), (-1, 4, -1), (1, -2, 1)),
  ((-1, 3, -2), (0, 0, 1), (1, -2, 1)),
  ((-1, 3, -2), (0, 0, 1), (1, -1, 1)),
  ((-1, 3, -2), (0, 1, 0), (1, -1, 1)),
  ((-1, 3, -2), (0, 1, -1), (1, -2, 1)),
  ((-1, 3, -2), (0, 1, -1), (1, -1, 1)),
  ((-1, 3, -2), (0, 1, 1), (1, -2, 1)),
  ((-1, 3, -2), (0, 2, 0), (1, -2, 1)),
  ((-1, 3, -2), (0, 2, -1), (1, -1, 1)),
  ((-1, 3, -2), (1, -2, 0), (1, -2, 1))]

def long11 : List Palette := [
  ((-1, 3, -2), (1, -2, 0), (1, -1, 1)),
  ((-1, 3, -2), (1, -2, 1), (1, -2, 2)),
  ((-1, 3, -2), (1, -2, 1), (1, -1, 1)),
  ((-1, 3, -2), (1, -2, 2), (1, -1, 1)),
  ((-1, 3, -1), (-1, 3, 0), (1, -1, 1)),
  ((-1, 3, -1), (-1, 4, 0), (1, -1, 1)),
  ((-1, 3, -1), (0, 0, 1), (1, -1, 1)),
  ((-1, 3, -1), (0, 1, 1), (1, -1, 1)),
  ((-1, 3, -1), (0, 2, 0), (1, -1, 1)),
  ((-1, 3, -1), (1, -2, 0), (1, -1, 1))]

def long12 : List Palette := [
  ((-1, 3, -1), (1, -2, 1), (1, -1, 1)),
  ((-1, 3, -1), (1, -2, 2), (1, -1, 1)),
  ((-1, 4, -3), (0, 1, -1), (1, -2, 1))]

def rejected : List Palette := long00 ++ long01 ++ long02 ++ long03 ++ long04 ++ long05 ++ long06 ++ long07 ++ long08 ++ long09 ++ long10 ++ long11 ++ long12
def remaining : List Palette := [
  ((-3, 5, -2), (-1, 2, 0), (1, -2, 1)),
  ((-2, 1, 2), (-1, 1, 1), (0, 0, 1)),
  ((-2, 4, -2), (-1, 2, 0), (1, -2, 1)),
  ((-1, 0, 1), (-1, 0, 2), (0, 0, 1)),
  ((-1, 0, 1), (-1, 0, 2), (1, -1, 1)),
  ((-1, 0, 1), (-1, 2, 0), (0, 0, 1)),
  ((-1, 0, 1), (0, 0, 1), (0, 1, -1)),
  ((-1, 1, 0), (-1, 2, 0), (0, 0, 1)),
  ((-1, 1, 0), (-1, 2, 0), (1, -2, 1)),
  ((-1, 1, 0), (0, 0, 1), (1, 0, -2)),
  ((-1, 1, 1), (-1, 2, 0), (0, 0, 1)),
  ((-1, 1, 1), (-1, 2, 0), (1, -1, 1)),
  ((-1, 1, 1), (0, 0, 1), (0, 1, -1)),
  ((-1, 1, 1), (0, 0, 1), (1, -1, -1)),
  ((-1, 1, 2), (0, 0, 1), (1, -1, -1)),
  ((-1, 2, -1), (-1, 2, 0), (0, 0, 1)),
  ((-1, 2, -1), (-1, 2, 0), (1, -1, 1)),
  ((-1, 2, -1), (-1, 2, 0), (2, -3, 1)),
  ((-1, 2, -1), (0, 0, 1), (0, 1, -1)),
  ((-1, 2, -1), (0, 0, 1), (1, -1, -1)),
  ((-1, 2, -1), (0, 1, 0), (1, -2, 1)),
  ((-1, 2, -1), (0, 1, -1), (1, -2, 1)),
  ((-1, 2, 0), (-1, 3, 0), (0, 0, 1)),
  ((-1, 2, 0), (0, 0, 1), (0, 1, 0)),
  ((-1, 2, 0), (0, 0, 1), (0, 1, -1)),
  ((-1, 2, 0), (0, 0, 1), (1, -1, -1)),
  ((-1, 2, 0), (0, 0, 1), (1, 0, -2)),
  ((-1, 2, 0), (0, 0, 1), (1, 0, -1)),
  ((-1, 3, -2), (-1, 3, -1), (1, -2, 1)),
  ((-1, 3, -2), (-1, 4, -2), (1, -2, 1)),
  ((-1, 3, -2), (0, 1, 0), (1, -2, 1)),
  ((-1, 3, -2), (0, 2, -1), (1, -2, 1)),
  ((-1, 3, -1), (0, 1, 0), (1, -1, 1)),
  ((-1, 3, -1), (0, 1, -1), (1, -1, 1)),
  ((-1, 4, -3), (0, 2, -1), (1, -2, 1)),
  ((-1, 5, -4), (0, 2, -1), (1, -2, 1))]
def catalog : List Palette := rejected ++ remaining

def evalQuadratic (v : Triple) (a : ℝ) := (v.1:ℝ) + v.2.1*a + v.2.2*a^2

/-- A cubic together with two additional normalized weights of the second die.
No restriction on the multiplicities of sums or differences is imposed. -/
def impossiblePalette (x : Palette) :=
  ∀ (A B : Die) (a : ℝ), uniform A B → a^3 + evalQuadratic x.1 a = 0 →
    A.values = {a} → B.values = {1-a, evalQuadratic x.2.1 a, evalQuadratic x.2.2 a} →
    B.values.card = 3 → False

theorem fairness (A B : Die) (h : uniform A B) (ha : (classes A).card ≤ 2) (hb : (classes B).card ≤ 4)
    (hr : ∀ k, (pairs A B k).card ≤ 3) : A.fair ∧ B.fair := by sorry

theorem four_ways (A B : Die) (h : uniform A B) (ha : (classes A).card ≤ 2) (hb : (classes B).card ≤ 4)
    (hn : ¬A.fair ∨ ¬B.fair) : ∃ k, 4 ≤ (pairs A B k).card := by sorry

theorem second_pair (A B : Die) (x y : ℤ) (h : uniform A B) (hd : dimension A ≤ 2)
    (hx : x ∈ B.labels) (hy : y ∈ B.labels) (hm : ∀ i ∈ B.labels, B.p i ≤ B.p x)
    (hl : B.p y < B.p x) : ¬uniqueRoll B x y ∨ ¬uniqueRoll B y y := by sorry

theorem rational_ratio (A B : Die) (x y : ℤ) (h : uniform A B) (hd : dimension A ≤ 2)
    (hx : x ∈ B.labels) (hy : y ∈ B.labels) (hne : x ≠ y)
    (hxx : uniqueRoll B x x) (hxy : uniqueRoll B x y) (hyy : uniqueRoll B y y) :
    ∃ q : ℚ, (q:ℝ) = B.p x / B.p y := by sorry

theorem product_relations (A B : Die) (x : ℤ) (h : uniform A B) (hd : dimension A ≤ 2) (hx : x ∈ A.labels)
    (hi : Irrational (A.weight x)) :
    3 ≤ degreeOf (A.weight x) ∧ degreeOf (A.weight x) ≤ (classes B).card ∧
    relations B (degreeOf (A.weight x)) := by sorry

theorem independence_test (A B : Die) (h : uniform A B) (hd : dimension A ≤ 2)
    (hi : independentProducts B) : A.fair ∧ B.fair := by sorry

theorem cubic_exclusions :
    catalog.Nodup ∧ catalog.length = 159 ∧
    ∃ L : List Palette, L.Sublist catalog ∧ L.length = 123 ∧ ∀ x ∈ L, impossiblePalette x := by sorry

theorem normalization (A B : Die) (h : uniform A B) :
    A.weight (base A) = 1 ∧ A.weight (A.labels.max' A.nonempty) = 1 ∧
    (∀ i ∈ A.labels, IsIntegral ℤ (A.weight i)) ∧
    (∀ k, (pairs A B k).Nonempty → ∑ p ∈ pairs A B k, A.weight p.1 * B.weight p.2 = 1) ∧
    (A.fair ↔ B.fair) ∧ weightField A = weightField B := by sorry

theorem first_fraction (A B : Die) (h : uniform A B) (ha : A.light.Nonempty) (hb : B.light.Nonempty) :
    A.light.min' ha - base A = B.light.min' hb - base B ∧
    A.weight (A.light.min' ha) + B.weight (B.light.min' hb) = 1 := by sorry

end Rolls
end Letac
