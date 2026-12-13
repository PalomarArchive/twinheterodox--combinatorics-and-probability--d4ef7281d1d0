module

public import LetacValues.Triple

@[expose] public section
noncomputable section
namespace Letac
open Finset Counts
variable {A B : Die}

/-- The quadratic vanishes on fibers of size one or two. -/
def excess (A B : Die) (s k : ℤ) : ℝ :=
  (tally A.labels B.labels s k)^2 - 3 * tally A.labels B.labels s k + 2

theorem excess_sum (A B : Die) (s : ℤ) :
    ∑ k ∈ domain A.labels B.labels s, excess A B s k =
      (∑ k ∈ domain A.labels B.labels s, (tally A.labels B.labels s k)^2)
      - 3 * ((A.labels.card : ℝ) * B.labels.card) + (domain A.labels B.labels s).card * 2 := by
  have cov : covers A.labels B.labels s (domain A.labels B.labels s) :=
    covers_of_subset (Subset.refl _) (Subset.refl _) _
  simp only [excess,sum_add_distrib,sum_sub_distrib,← mul_sum,card_total cov,sum_const,nsmul_eq_mul]

theorem tally_difference (A B : Die) (k : ℤ) :
    tally A.labels B.labels (-1) k = ((diagonal A B k).card : ℝ) := by
  unfold tally diagonal
  simp only [neg_one_mul,← sub_eq_add_neg]
  rw [← sum_product' A.labels B.labels (fun x y ↦ if x-y=k then (1:ℝ) else 0)]
  exact sum_boole _ _

theorem excess_difference (A B : Die) (k : ℤ) : 0 ≤ excess A B (-1) k := by
  rw [excess,tally_difference]
  rcases le_or_gt (diagonal A B k).card 1 with h|h
  · have h' : ((diagonal A B k).card : ℝ) ≤ 1 := by exact_mod_cast h
    nlinarith
  · have h' : (2:ℝ) ≤ (diagonal A B k).card := by exact_mod_cast (show 2 ≤ _ from h)
    nlinarith

theorem excess_positive (h : uniform A B) (ha : A.light.Nonempty) :
    0 < ∑ k ∈ domain A.labels B.labels (-1), excess A B (-1) k := by
  obtain ⟨k,j,hm,hc⟩ := h.triple ha
  obtain ⟨hx,hj,he⟩ := mem_diagonal.mp hm
  have hk : k ∈ domain A.labels B.labels (-1) := mem_image.mpr
    ⟨(A.light.min' ha,j),mem_product.mpr ⟨hx,hj⟩,by simpa [sub_eq_add_neg] using he⟩
  apply lt_of_lt_of_le _ (single_le_sum (f:=excess A B (-1))
    (fun i _ ↦ excess_difference A B i) hk)
  rw [excess,tally_difference]
  have h' : (3:ℝ) ≤ (diagonal A B k).card := by exact_mod_cast hc
  nlinarith

theorem excess_zero (thin : ∀ k, (pairs A B k).card ≤ 2) :
    ∑ k ∈ domain A.labels B.labels 1, excess A B 1 k = 0 := by
  apply sum_eq_zero
  intro k hk
  obtain ⟨⟨x,y⟩,hm,he⟩ := mem_image.mp hk
  have hp : 0 < (pairs A B k).card := card_pos.mpr
    ⟨(x,y),mem_filter.mpr ⟨hm,by simpa using he⟩⟩
  have ht := thin k
  rw [excess,natural]
  change ((pairs A B k).card : ℝ)^2 - 3 * (pairs A B k).card + 2 = 0
  rcases (show (pairs A B k).card = 1 ∨ (pairs A B k).card = 2 by omega) with h|h <;>
    rw [h] <;> norm_num

/-- Equality of the two second moments and a difference triple suffice.
There is no need for an upper bound on the size of a difference fiber. -/
theorem uniform.more_differences (h : uniform A B) (ha : ¬ A.fair)
    (thin : ∀ k, (pairs A B k).card ≤ 2) :
    ((A.labels ×ˢ B.labels).image (fun t ↦ t.1+t.2)).card <
    ((A.labels ×ˢ B.labels).image (fun t ↦ t.1-t.2)).card := by
  have hn : A.light.Nonempty := card_pos.mp (Nat.pos_of_ne_zero (mt A.fair_iff.mpr ha))
  have pos := excess_positive h hn
  have zero := excess_zero thin
  have he := same_square (covers_of_subset (Subset.refl A.labels) (Subset.refl B.labels) 1)
    (covers_of_subset (Subset.refl A.labels) (Subset.refl B.labels) (-1))
  rw [excess_sum] at pos
  rw [excess_sum,he] at zero
  have hc : ((domain A.labels B.labels 1).card : ℝ) <
      (domain A.labels B.labels (-1)).card := by linarith
  have hc' : (domain A.labels B.labels 1).card <
      (domain A.labels B.labels (-1)).card := by exact_mod_cast hc
  simpa [domain,sub_eq_add_neg] using hc'

end Letac
