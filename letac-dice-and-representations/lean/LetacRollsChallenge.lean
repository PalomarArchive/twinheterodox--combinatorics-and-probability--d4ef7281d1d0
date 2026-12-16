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

namespace Letac.Rolls

/-- Low-to-high integer coefficients. Only shift the first four positions. -/
structure Expr where
  k : ℤ
  l : ℤ
  m : ℤ
  n : ℤ
  o : ℤ
deriving DecidableEq

namespace Expr
def zero : Expr := ⟨0,0,0,0,0⟩
def unit : Expr := ⟨1,0,0,0,0⟩
def var : Expr := ⟨0,1,0,0,0⟩
def comp : Expr := ⟨1,-1,0,0,0⟩
def times (p : Expr) : Expr := ⟨0,p.k,p.l,p.m,p.n⟩
def plus (p q : Expr) : Expr := ⟨p.k+q.k,p.l+q.l,p.m+q.m,p.n+q.n,p.o+q.o⟩
def minus (p q : Expr) : Expr := ⟨p.k-q.k,p.l-q.l,p.m-q.m,p.n-q.n,p.o-q.o⟩
def rest (p q : Expr) := (unit.minus p).minus q

noncomputable def atReal (a : ℝ) (p : Expr) :=
  (p.k:ℝ) + p.l*a + p.m*a^2 + p.n*a^3 + p.o*a^4

def prior := [zero,var,comp,comp.times]
def later (c : Expr) := [zero,var,comp,comp.times,c,c.times]
def options (s t : List Expr) := s.flatMap (fun p ↦ t.map (rest p))
end Expr

def free (a : ℝ) := ∀ r s t : ℚ, (r:ℝ) + s*a + t*a^2 = 0 → r=0 ∧ s=0 ∧ t=0

def cubic (m : Triple) : Expr := ⟨m.1,m.2.1,m.2.2,1,0⟩
def quadratic (v : Triple) : Expr := ⟨v.1,v.2.1,v.2.2,0,0⟩

namespace Tables
open Expr

def disc (p : Expr) : ℤ := p.m^2*p.l^2-4*p.l^3-4*p.m^3*p.k-27*p.k^2+18*p.m*p.l*p.k

/-- Pad a one-term row with zero. Both summands can be chosen freely. -/
def next (L known : List Expr) :=
  ((options L L).filter fun q ↦ decide (q ∉ zero :: unit :: known)).dedup

def drawings : List (Expr × Expr) :=
  (next prior [comp]).flatMap fun c ↦ (next (later c) [comp,c]).map fun d ↦ (c,d)

/-- At most three terms, listed in nondecreasing order of their positions
in the alphabet. Each tail includes its first element, so repeats are allowed. -/
def residuals (c d : Expr) : List Expr :=
  [zero,comp,c,d,var,comp.times,c.times,d.times].tails.flatMap fun
    | [] => []
    | x::xs => (x::xs).tails.flatMap fun
      | [] => []
      | y::ys => (y::ys).map fun z ↦ (rest x y).minus z

def swapCD (x : Palette) : Palette := (x.1,x.2.2,x.2.1)

/-- A monic integer cubic with independent powers, a negative discriminant
and a real root between zero and one. One nonzero residual must vanish
there. The two displayed quadratic representatives have the proposed values. -/
def ordered (x : Palette) : Prop :=
  ∃ c d g a, (c,d) ∈ drawings ∧ g ∈ residuals c d ∧ g ≠ zero ∧ atReal a g = 0 ∧
    free a ∧ disc (cubic x.1) < 0 ∧ atReal a (cubic x.1) = 0 ∧ 0 < a ∧ a < 1 ∧
    atReal a c ∈ Set.Ioo (0:ℝ) 1 ∧ atReal a d ∈ Set.Ioo (0:ℝ) 1 ∧
    atReal a c ≠ 1-a ∧ atReal a d ≠ 1-a ∧ atReal a c ≠ atReal a d ∧
    atReal a (quadratic x.2.1) = atReal a c ∧ atReal a (quadratic x.2.2) = atReal a d

def admissible (x : Palette) := ordered x ∨ ordered (swapCD x)

end Tables

theorem drawing_count :
    (Tables.next Expr.prior [Expr.comp]).length = 7 ∧ Tables.drawings.length = 106 := by sorry

theorem admissible_tables :
    (∀ x : Palette, Tables.admissible x ↔ x ∈ catalog ∨ Tables.swapCD x ∈ catalog) ∧
    (∀ x ∈ catalog, Tables.swapCD x ∉ catalog) := by sorry

end Letac.Rolls
