module

public import Letac.Layouts

@[expose] public section
noncomputable section
namespace Letac.Wide

/-- The two extreme contributions leave a gap strictly between the two
possible positive small contributions. -/
theorem bothEnds {a c b t d e g : ℝ}
    (ha : 0 < a ∧ a < 1) (hb : 0 < b) (hl : a+b=1) (hr : c+t=1)
    (h₀ : a*b + d = 1) (h₁ : a*t + d = 1) (h₂ : a*d + e + t = 1)
    (h₃ : a*e + d + g = 1) (h₄ : a*g + d + e = 1)
    {i j k l m : ℝ} (hi : i=0 ∨ i=1) (hj : j=0 ∨ j=1) (hk : k=0 ∨ k=1)
    (hl' : l=0 ∨ l=1) (hm : m=0 ∨ m=1)
    (hs : i*a + j*c + k*d + l*e + m*g + b + t = 1) : False := by
  have ht : b=t := mul_left_cancel₀ ha.1.ne' (add_right_cancel (h₀.trans h₁.symm))
  subst t
  have hc : a=c := add_right_cancel (hl.trans hr.symm)
  subst c
  have hg : e=g := sub_eq_zero.mp (Or.resolve_left
    (mul_eq_zero.mp (show (1-a)*(e-g)=0 by linarith only [h₃,h₄])) (sub_pos.mpr ha.2).ne')
  subst g
  have he : e=a^2*b := by
    linarith only [h₂,hl,congrArg (fun w : ℝ ↦ a*w) h₀]
  have heq : (a*b)*(a^2+a-1) = 0 := by
    linarith only [h₃,h₀,congrArg (fun w : ℝ ↦ (a+1)*w) he]
  have heq' := (mul_eq_zero.mp heq).resolve_left (mul_pos ha.1 hb).ne'
  have hb' : b=a^2 := by linarith only [hl,heq']
  have he' : e=b^2 := by rw [he,← hb',sq]
  have hlb : 3/5 < a := by
    by_contra! h
    nlinarith only [heq',mul_nonneg ha.1.le (sub_nonneg.mpr h),h]
  have hub : a < 5/8 := by nlinarith only [heq',sq_nonneg (a-5/8)]
  have bl : 3/8 < b := by linarith only [hub,hl]
  have bu : b < 2/5 := by linarith only [hlb,hl]
  have el : 9/64 < e := by nlinarith only [bl,he',sq_nonneg (b-3/8)]
  have eu : e < 4/25 := by nlinarith only [he',bu,mul_nonneg hb.le (sub_nonneg.mpr bu.le)]
  have hd : 3/5 < d := by nlinarith only [h₀,bu,mul_pos (sub_pos.mpr ha.2) hb]
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;>
    rcases hl' with rfl|rfl <;> rcases hm with rfl|rfl <;>
    linarith only [hlb,bl,bu,el,eu,hd,hs]

end Letac.Wide
