module

public import Letac

@[expose] public section
noncomputable section
namespace Letac
open Finset

theorem seven_lighter (A B : Die) (h : uniform A B)
    (hs : A.light.card + B.light.card ≤ 7) : A.fair ∧ B.fair :=
  fairness A B h hs

theorem one_lighter (A B : Die) (h : uniform A B)
    (ha : A.light.card = 1) : 8 ≤ B.light.card :=
  h.eight_partner ha

theorem existence (S T : Finset ℤ) (hs : S.Nonempty) (ht : T.Nonempty)
    (hc : S.card + T.card ≤ 11) :
    (∃ A B : Die, A.labels = S ∧ B.labels = T ∧ uniform A B) ↔ distinctTotals S T :=
  support_iff fairness hs ht hc

theorem uniqueness (A B : Die) (hc : A.labels.card + B.labels.card ≤ 11)
    (h : uniform A B) : (∀ x ∈ A.labels, A.p x = 1 / (A.labels.card : ℝ)) ∧
      (∀ y ∈ B.labels, B.p y = 1 / (B.labels.card : ℝ)) ∧ distinctTotals A.labels B.labels :=
  support_unique fairness hc h

theorem twelve_labels (A B : Die) (h : uniform A B) (ha : ¬ A.fair)
    (hle : A.labels.card ≤ B.labels.card) (hs : A.labels.card + B.labels.card = 12) :
    A.light.card + 2 = A.labels.card ∧ B.light.card + 2 = B.labels.card ∧
    ((A.labels.card = 4 ∧ B.labels.card = 8) ∨ (A.labels.card = 5 ∧ B.labels.card = 7) ∨
     (A.labels.card = 6 ∧ B.labels.card = 6)) :=
  twelve fairness no_one_seven h ha hle hs

theorem common_probability (A B : Die) (h : uniform A B) (a b : ℝ)
    (hA : ∀ i ∈ A.light, A.p i = a) (hB : ∀ j ∈ B.light, B.p j = b) :
    A.fair ∧ B.fair :=
  Counts.common h hA hB

theorem position_splits : excludes 2 4 ∧ excludes 3 3 ∧ excludes 2 5 ∧ excludes 3 4 :=
  ⟨no_two_four,no_three_three,no_two_five,no_three_four⟩

theorem single_splits : excludes 1 6 ∧ excludes 1 7 :=
  ⟨no_one_six,no_one_seven⟩

theorem weight_integral (A B : Die) (h : uniform A B) (x : ℤ) (hx : x ∈ A.labels) :
    IsIntegral ℤ (A.weight x) :=
  Fields.integral h hx

theorem coefficient_field (A B : Die) (h : uniform A B) (x y : ℤ) (hne : x ≠ y)
    (hs : A.light = {x,y}) (K : IntermediateField ℚ ℝ) :
    ((∀ i ∈ A.labels, A.weight i ∈ K) ∧ (∀ i ∈ B.labels, B.weight i ∈ K)) ↔
      A.weight x ∈ K ∧ A.weight y ∈ K :=
  Fields.coefficient_field A B h x y hne hs K

theorem relative_bound (A B : Die) (h : uniform A B) (x y : ℤ) (hne : x ≠ y)
    (hs : A.light = {x,y})
    (hd : 1 < (minpoly (IntermediateField.adjoin ℚ {A.weight x}) (A.weight y)).natDegree) :
    2 * (minpoly (IntermediateField.adjoin ℚ {A.weight x}) (A.weight y)).natDegree ≤
      B.light.card :=
  Fields.relative_bound A B h x y hne hs hd

theorem six_bound (A B : Die) (h : uniform A B) (x y : ℤ) (hne : x ≠ y)
    (hs : A.light = {x,y}) (hb : B.light.card = 6) :
    (minpoly (IntermediateField.adjoin ℚ {A.weight x}) (A.weight y)).natDegree ≤ 3 ∧
    (minpoly (IntermediateField.adjoin ℚ {A.weight y}) (A.weight x)).natDegree ≤ 3 :=
  Fields.six_bound A B h x y hne hs hb

theorem affine_bound (A B : Die) (h : uniform A B) (x y : ℤ) (hne : x ≠ y)
    (hs : A.light = {x,y}) (v r : ℚ) (he : A.weight y = (v:ℝ)+r*A.weight x) :
    2 * (minpoly ℚ (A.weight x)).natDegree ≤ B.light.card + 3 :=
  Fields.affine_bound A B h x y hne hs v r he

end Letac
