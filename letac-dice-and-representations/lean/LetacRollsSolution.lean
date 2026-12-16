module

public import LetacRolls

@[expose] public section
noncomputable section
namespace Letac
open Finset
namespace Rolls
open Polynomial Matrix
open scoped Classical

theorem fairness (A B : Die) (h : uniform A B) (ha : (classes A).card ≤ 2) (hb : (classes B).card ≤ 4)
    (hr : ∀ k, (pairs A B k).card ≤ 3) : A.fair ∧ B.fair :=
  four h ha hb hr

theorem four_ways (A B : Die) (h : uniform A B) (ha : (classes A).card ≤ 2) (hb : (classes B).card ≤ 4)
    (hn : ¬A.fair ∨ ¬B.fair) : ∃ k, 4 ≤ (pairs A B k).card :=
  at_least_four h ha hb hn

theorem second_pair (A B : Die) (x y : ℤ) (h : uniform A B) (hd : dimension A ≤ 2)
    (hx : x ∈ B.labels) (hy : y ∈ B.labels) (hm : ∀ i ∈ B.labels, B.p i ≤ B.p x)
    (hl : B.p y < B.p x) : ¬uniqueRoll B x y ∨ ¬uniqueRoll B y y :=
  second_representation h hd hx hy hm hl

theorem rational_ratio (A B : Die) (x y : ℤ) (h : uniform A B) (hd : dimension A ≤ 2)
    (hx : x ∈ B.labels) (hy : y ∈ B.labels) (hne : x ≠ y)
    (hxx : uniqueRoll B x x) (hxy : uniqueRoll B x y) (hyy : uniqueRoll B y y) :
    ∃ q : ℚ, (q:ℝ) = B.p x / B.p y :=
  probability_ratio h hd hx hy hne hxx hxy hyy

theorem product_relations (A B : Die) (x : ℤ) (h : uniform A B) (hd : dimension A ≤ 2) (hx : x ∈ A.labels)
    (hi : Irrational (A.weight x)) :
    3 ≤ degreeOf (A.weight x) ∧ degreeOf (A.weight x) ≤ (classes B).card ∧
    relations B (degreeOf (A.weight x)) :=
  class_products h hd hx hi

theorem independence_test (A B : Die) (h : uniform A B) (hd : dimension A ≤ 2)
    (hi : independentProducts B) : A.fair ∧ B.fair :=
  independent_fair h hd hi

theorem cubic_exclusions :
    catalog.Nodup ∧ catalog.length = 159 ∧
    ∃ L : List Palette, L.Sublist catalog ∧ L.length = 123 ∧ ∀ x ∈ L, impossiblePalette x :=
  unrestricted_tables

theorem normalization (A B : Die) (h : uniform A B) :
    A.weight (base A) = 1 ∧ A.weight (A.labels.max' A.nonempty) = 1 ∧
    (∀ i ∈ A.labels, IsIntegral ℤ (A.weight i)) ∧
    (∀ k, (pairs A B k).Nonempty → ∑ p ∈ pairs A B k, A.weight p.1 * B.weight p.2 = 1) ∧
    (A.fair ↔ B.fair) ∧ weightField A = weightField B :=
  normalize h

theorem first_fraction (A B : Die) (h : uniform A B) (ha : A.light.Nonempty) (hb : B.light.Nonempty) :
    A.light.min' ha - base A = B.light.min' hb - base B ∧
    A.weight (A.light.min' ha) + B.weight (B.light.min' hb) = 1 :=
  common_first h ha hb

end Rolls
end Letac

namespace Letac.Rolls

theorem drawing_count :
    (Tables.next Expr.prior [Expr.comp]).length = 7 ∧ Tables.drawings.length = 106 :=
  Tables.drawing_counts

theorem admissible_tables :
    (∀ x : Palette, Tables.admissible x ↔ x ∈ catalog ∨ Tables.swapCD x ∈ catalog) ∧
    (∀ x ∈ catalog, Tables.swapCD x ∉ catalog) :=
  ⟨Tables.match_iff,Tables.no_exchange⟩

end Letac.Rolls
