module

public import LetacValues.Outside

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {a c s v w : ℝ}

theorem uniform.exclude_last (h : uniform A B) (t : thin A B)
    (eA : A.values = {a,c}) (hn : a ≠ c) (d : Opposite B a c s v (1-a)) : False := by
  have ma : a ∈ A.values := by simp [eA]
  have mc : c ∈ A.values := by simp [eA]
  have ha := h.values_range ma
  have hc := h.values_range mc
  have hv := h.swap.values_range d.mv
  have hs := h.swap.values_range d.ms
  have hs' : s*c=a := by linarith only [d.f]
  have hv' : v*c=1-a*(1-a) := by linarith only [d.g]
  have eq : c=2*a^2-a+1 := by
    linear_combination -c*d.e + a*hs' + hv'
  have al : 0 < 1-2*a := pos_of_mul_pos_right (by nlinarith [hc.2] : 0 < a*(1-2*a)) ha.1.le
  have ac : a < c := by nlinarith [sq_nonneg a]
  have vl : 1-a < v := by nlinarith [mul_lt_of_lt_one_right hv.1 hc.2,sq_pos_of_pos ha.1]
  obtain ⟨i,hi,j,hj,he⟩ := h.residual t mc
  have hi' := h.value hi
  rw [eA,mem_insert,mem_insert,mem_singleton] at hi'
  have ia : a ≤ A.weight i := by rcases hi' with e|e|e <;> linarith [ha.2]
  have small : B.weight j < 1-a := by
    by_contra! hu
    have := mul_le_mul ia hu (by linarith [ha.2]) (h.weight_range hi).1.le
    nlinarith [sq_pos_of_pos ha.1]
  have js : B.weight j=s := by
    rcases h.outside t eA hn d j hj with hj'|hj'
    · rw [mem_insert,mem_insert,mem_singleton] at hj'
      rcases hj' with e|e|e <;> linarith
    · rw [min_eq_left ac.le] at hj'
      exact (small.not_ge hj').elim
  rw [js] at he
  have ie : A.weight i=a := by
    by_contra hd
    have ci : c ≤ A.weight i := by
      rcases hi' with e|e|e
      · linarith [hc.2]
      · exact (hd e).elim
      · exact e.ge
    nlinarith [mul_le_mul_of_nonneg_right ci hs.1.le,sq_pos_of_pos ha.1]
  rw [ie] at he
  have es : s=1-2*a := by
    apply mul_left_cancel₀ ha.1.ne'
    linarith only [he,eq]
  rw [es] at hs'
  have quarter : 4*(a*(1-a+a^2))=1 := by
    linear_combination (1-2*a)*eq - hs'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ma
  have hI := h.integral (mem_filter.mp hi).1
  have h₀ := hI.mul (((isIntegral_one (R:=ℤ) (B:=ℝ)).sub hI).add (hI.pow 2))
  apply not_fraction h₀ (by linarith only [quarter]) (by linarith only [quarter]) (1/4)
  push_cast
  linarith only [quarter]

end Letac
