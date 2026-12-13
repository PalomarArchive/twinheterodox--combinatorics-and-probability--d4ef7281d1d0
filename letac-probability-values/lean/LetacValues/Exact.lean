module

public import LetacValues.Difference
public import LetacValues.Spread

@[expose] public section
noncomputable section
namespace Letac
open Finset Counts
variable {A B : Die}

/-- The cross equations for four pairs would force two first-die
weights to agree. Three pairs already require distinct first weights. -/
theorem uniform.at_most_three (h : uniform A B) (t : thin A B) (k : ℤ) :
    (diagonal A B k).card ≤ 3 := by
  by_contra! bad
  obtain ⟨p,q,r,s,hp,hq,hr,hs,pq,pr,ps,qr,qs,rs⟩ := three_lt_card_iff.mp bad
  have diff := h.separate t hp hq hr pq pr qr
  have diff' := h.separate t hr hs hp rs pr.symm ps.symm
  have formula {u} (hu : u ∈ diagonal A B k) (pu : p ≠ u) (qu : q ≠ u) :
      2*A.weight q.1*A.weight u.1*B.weight p.2 =
      A.weight q.1+A.weight u.1-A.weight p.1 := by
    linear_combination A.weight u.1 * h.cross_pair t hp hq pq +
      A.weight q.1 * h.cross_pair t hp hu pu - A.weight p.1 * h.cross_pair t hq hu qu
  apply mul_ne_zero (sub_ne_zero.mpr diff) (sub_ne_zero.mpr diff')
  linear_combination A.weight r.1 * formula hs ps qs - A.weight s.1 * formula hr pr qr

theorem uniform.exact_differences (h : uniform A B) (t : thin A B) :
    ((A.labels ×ˢ B.labels).image (fun p ↦ p.1-p.2)).card =
      ((A.labels ×ˢ B.labels).image (fun p ↦ p.1+p.2)).card +
      (((A.labels ×ˢ B.labels).image (fun p ↦ p.1-p.2)).filter
        (fun k ↦ (diagonal A B k).card=3)).card := by
  let F := domain A.labels B.labels (-1)
  let T := F.filter (fun k ↦ (diagonal A B k).card=3)
  have eq : ∑ k ∈ F, excess A B (-1) k = (T.card:ℝ)*2 := by
    calc
      _ = ∑ k ∈ F, if (diagonal A B k).card=3 then (2:ℝ) else 0 := by
        apply sum_congr rfl
        intro k hk
        obtain ⟨⟨x,y⟩,hm,he⟩ := mem_image.mp hk
        have hl : 0 < (diagonal A B k).card := card_pos.mpr
          ⟨(x,y),mem_filter.mpr ⟨hm,by simpa [sub_eq_add_neg] using he⟩⟩
        have hu := h.at_most_three t k
        rw [excess,tally_difference]
        rcases (show (diagonal A B k).card=1 ∨ (diagonal A B k).card=2 ∨
            (diagonal A B k).card=3 by omega) with e|e|e <;> rw [e] <;> norm_num
      _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]
  have zero := excess_zero t
  have he := same_square (covers_of_subset (Subset.refl A.labels) (Subset.refl B.labels) 1)
    (covers_of_subset (Subset.refl A.labels) (Subset.refl B.labels) (-1))
  unfold F at eq
  rw [excess_sum] at eq
  rw [excess_sum,he] at zero
  have hc : ((domain A.labels B.labels (-1)).card : ℝ) =
      (domain A.labels B.labels 1).card + (T.card:ℝ) := by linarith
  have hc' : (domain A.labels B.labels (-1)).card =
      (domain A.labels B.labels 1).card + T.card := by exact_mod_cast hc
  simpa [T,F,domain,sub_eq_add_neg] using hc'

end Letac
