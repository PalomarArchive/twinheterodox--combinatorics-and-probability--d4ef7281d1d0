module

public import LetacValues.Complement

@[expose] public section
noncomputable section
namespace Letac

/-- Cross equations from a difference triple, together with a counterpart for
each of three products, exclude the two-against-three case. -/
theorem no_fit {a c s v w : ℝ} (ha : 0 < a ∧ a < 1) (hc : 0 < c ∧ c < 1)
    (hne : a ≠ c) (e : v+a*s=1) (f : w+c*s=1) (g : a*w+c*v=1)
    (partner : 1-a = s ∨ 1-a = v ∨ 1-a = w)
    (hs : Fits a c s v w s) (hv : Fits a c s v w (a*v)) (hw : Fits a c s v w (c*w)) :
    False := by
  rcases partner with rfl|rfl|rfl
  · have hd : 0 < 2*a^2-2*a+1 := by nlinarith [sq_nonneg (2*a-1)]
    have hcd : c*(2*a^2-2*a+1) = 1-a := by
      linear_combination g - c*e - a*f
    have gc : c = (1-a)/(2*a^2-2*a+1) := (eq_div_iff hd.ne').mpr hcd
    have gv : v = 1-a*(1-a) := by linarith
    have gw : w = a^2/(2*a^2-2*a+1) := by
      apply (eq_div_iff hd.ne').mpr
      linear_combination (2*a^2-2*a+1)*f - (1-a)*hcd
    have hh : 0 < 2*a-1 := by
      have := mul_lt_mul_of_pos_right hc.2 hd
      rw [hcd] at this
      exact pos_of_mul_pos_right (by nlinarith : 0 < a*(2*a-1)) ha.1.le
    have ht : 2*a^3-2*a^2+2*a-1 ≠ 0 := by
      intro h
      apply hne
      apply mul_right_cancel₀ hd.ne'
      linarith only [h,hcd]
    rw [gc,gv,gw] at hv hw
    exact Test.cubic ha.1 (Test.high ha.1 hh (by linarith [ha.2]) ht hw) hv
  · have : s = 1 := by
      apply mul_left_cancel₀ ha.1.ne'
      linarith
    rw [this,mul_one] at f
    nlinarith [mul_pos ha.1 hc.1]
  · have hsc : s*c=a := by nlinarith
    have hvc : v*c=1-a*(1-a) := by nlinarith
    have gc : c=2*a^2-a+1 := by
      linear_combination -c*e + a*hsc + hvc
    have gs := (eq_div_iff hc.1.ne').mpr hsc
    have gv := (eq_div_iff hc.1.ne').mpr hvc
    have hh : 0 < 1-2*a :=
      pos_of_mul_pos_right (by nlinarith [hc.2] : 0 < a*(1-2*a)) ha.1.le
    rw [gs,gv,gc] at hs
    exact Test.low ha.1 hh hs

end Letac
