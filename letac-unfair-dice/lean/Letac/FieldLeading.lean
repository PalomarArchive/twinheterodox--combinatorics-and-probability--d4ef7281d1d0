module

public import Letac.FieldProbe

@[expose] public section
noncomputable section
namespace Letac
open Finset

namespace Fields

variable {E : Type} [Field E] [Algebra E ℝ]
variable {b : ℤ → ℝ} {t u : ℤ} {a c w r : ℝ} {j : ℕ}

theorem first_power (R : Relation b t u a c) (T : Pivot E t u w a c r)
    (P : Probe E w j) :
    (∀ k : ℤ, k < j*t → P.f (b k) = 0) ∧ P.f (b (j*t)) = (-r)^j := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,R.start,pow_zero]
    exact ⟨fun k hk => by rw [R.below k hk,map_zero],by simpa using P.top⟩
  | succ j ih =>
    obtain ⟨low,top⟩ := ih P.prev
    have ht := R.ht
    have hu := R.hu
    have recurrence (k : ℤ) (hk : k ≤ (j:ℤ)*t + t) (hp : ∀ l < k, P.f (b l) = 0) :
        P.f (b k) = -r * P.prev.f (b (k-t)) := by
      obtain ⟨z,h⟩ := apply_relation R P.f k
      have hz : T.s * P.f (w * b (k-u)) = 0 := by
        rcases T.late with hs|hs
        · rw [hs,zero_mul]
        · exact mul_eq_zero_of_right _ (low (k-u) (by omega))
      have hsum : (∑ i ∈ R.S, P.f (b (k-R.step i))) = 0 := by
        apply sum_eq_zero
        intro i hi
        exact hp _ (sub_lt_self _ (R.positive i hi))
      rw [P.const,P.one (by omega),hsum,T.first,T.second,hz,hp (k-t) (by omega),hp (k-u) (by omega)] at h
      change P.f (b k) = -r * P.f (w*b (k-t))
      linarith only [h]
    rw [Nat.cast_succ,add_mul,one_mul]
    have below : ∀ k : ℤ, k < (j:ℤ)*t+t → P.f (b k) = 0 := by
      intro k
      induction k using Int.strongRec (m:=0) with
      | lt k hk => intro; rw [R.below _ hk,map_zero]
      | ge k _ ih =>
        intro hk
        rw [recurrence _ hk.le (fun l hl => ih l hl (hl.trans hk)),low _ (by omega),mul_zero]
    refine ⟨below,?_⟩
    rw [recurrence _ le_rfl below,add_sub_cancel_right,top,pow_succ']

variable {A B : Die}

theorem is_light (h : uniform A B) (d : Bool) (k : ℤ) (P : Probe E w j)
    (hj : 0 < j) (hne : P.f (line d B k) ≠ 0) : place d B k ∈ B.light := by
  by_contra hn
  apply hne
  rw [line,h.swap.coeff _ hn]
  rcases B.indicator_cases (place d B k) with hi|hi
  · rw [hi,map_zero]
  · rw [hi,P.one hj]

end Fields
end Letac
