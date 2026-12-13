module

public import LetacValues.Residual

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {a c : ℝ}

theorem uniform.first_weights (h : uniform A B) (t : thin A B)
    (eA : A.values = {a,c}) (hn : a ≠ c) (ha : A.light.Nonempty)
    (hf : A.weight (A.light.min' ha) = a) :
    Opposite B a c (1-a) (1-a*(1-a)) (1-c*(1-a)) := by
  have hB : B.light.Nonempty := (h.partner ha).imp (fun _ he ↦ he.1)
  have e : A.weight (A.light.min' ha) + B.weight (B.light.min' hB) = 1 := h.endpoint ha hB true
  obtain ⟨s,v,w,d,hw⟩ := h.sort_triple t eA hn (h.swap.triple hB)
  have eq : B.weight (B.light.min' hB) = 1-a := by linarith only [hf,e]
  rw [eq,mem_insert,mem_insert,mem_singleton] at hw
  have hs : 1-a = s := by
    rcases hw with he|he|he
    · exact he
    · have ha' := (h.values_range (show a ∈ A.values by simp [eA])).1
      have hl := (h.swap.values_range d.ms).2
      nlinarith [d.e,mul_lt_of_lt_one_right ha' hl]
    · subst w
      exact (h.exclude_last t eA hn d).elim
  subst s
  rw [show 1-a*(1-a)=v by linarith only [d.e],show 1-c*(1-a)=w by linarith only [d.f]]
  exact d

theorem Opposite.formula (d : Opposite B a c (1-a) (1-a*(1-a)) (1-c*(1-a)))
    (ha : 0 < a ∧ a < 1) (hc : 0 < c ∧ c < 1) :
    1/2 < a ∧ c = (1-a)/(a^2+(1-a)^2) ∧ 1-a < c := by
  have hd : 0 < a^2+(1-a)^2 := by nlinarith [sq_nonneg (2*a-1)]
  have hcd : c*(a^2+(1-a)^2) = 1-a := by linear_combination d.g
  have hh : 0 < 2*a-1 := by
    have := mul_lt_mul_of_pos_right hc.2 hd
    rw [hcd] at this
    exact pos_of_mul_pos_right (by nlinarith : 0 < a*(2*a-1)) ha.1.le
  refine ⟨by linarith,(eq_div_iff hd.ne').mpr hcd,?_⟩
  have lt : a^2+(1-a)^2 < 1 := by nlinarith [mul_lt_of_lt_one_right ha.1 ha.2]
  linarith only [hcd,mul_lt_of_lt_one_right hc.1 lt]

end Letac
