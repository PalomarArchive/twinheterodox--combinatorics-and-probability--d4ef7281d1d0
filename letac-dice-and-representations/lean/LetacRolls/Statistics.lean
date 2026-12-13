module

public import LetacRolls.Exchange

@[expose] public section
namespace Letac.Rolls
open Finset
namespace Score
variable (w : Score) (f : Roll → ℕ)

def stat (S : Finset Roll) :=
  ∑ p ∈ S, ∑ q ∈ S, if p=q then (0:ℤ) else w.pair (f p) (f q)

theorem twice (S : Finset Roll) :
    2*w.total (types f S) = 2*(∑ p ∈ S, w.single (f p)) + w.stat f S := by
  rw [w.total_perm (types_perm _ _)]
  induction S using Finset.induction_on with
  | empty => simp [stat,total]
  | @insert x S hx ih =>
    have hp := (toList_insert hx).map f
    have hs : w.stat f (insert x S) =
        2*(∑ y ∈ S, w.pair (f x) (f y)) + w.stat f S := by
      simp only [stat,sum_insert hx,ite_true,zero_add,sum_add_distrib]
      have hm : (∑ y ∈ S, if x=y then (0:ℤ) else w.pair (f x) (f y)) =
          ∑ y ∈ S, w.pair (f x) (f y) :=
        sum_congr rfl fun y hy ↦ ite_eq_right (by rintro rfl; contradiction)
      have hn : (∑ y ∈ S, if y=x then (0:ℤ) else w.pair (f y) (f x)) =
          ∑ y ∈ S, w.pair (f x) (f y) := by
        apply sum_congr rfl
        intro y hy
        rw [ite_eq_right (show y≠x by rintro rfl;contradiction),w.symm]
      rw [hm,hn]
      ring
    rw [w.total_perm hp,List.map_cons,total,margin,List.map_map,sum_map_toList,hs,sum_insert hx]
    simp only [Function.comp_apply]
    linarith

def part (S : Finset Roll) (g : Roll → ℤ) (k : ℤ) := S.filter (fun p ↦ g p = k)

theorem aggregate (S : Finset Roll) (g : Roll → ℤ) :
    2*(∑ k ∈ S.image g, w.total (types f (part S g k))) =
    2*(∑ p ∈ S, w.single (f p)) +
    ∑ t ∈ S ×ˢ S, if g t.1 = g t.2 ∧ t.1 ≠ t.2 then w.pair (f t.1) (f t.2) else 0 := by
  rw [mul_sum]
  simp only [twice,sum_add_distrib,← mul_sum]
  have he (z : Roll → ℤ) :
      ∑ k ∈ S.image g, ∑ t ∈ part S g k, z t = ∑ t ∈ S, z t :=
    sum_fiberwise_of_maps_to (fun _ h ↦ mem_image_of_mem g h) z
  rw [he,sum_product]
  conv_rhs =>
    rhs
    rw [← he]
  congr 1
  apply sum_congr rfl
  intro k hk
  unfold stat
  apply sum_congr rfl
  intro i hi
  have hi' := (mem_filter.mp hi).2
  rw [part,sum_filter]
  refine sum_congr rfl fun j hj ↦ ?_
  simp only [hi']
  split_ifs <;> first | rfl | tauto

end Score
end Letac.Rolls
