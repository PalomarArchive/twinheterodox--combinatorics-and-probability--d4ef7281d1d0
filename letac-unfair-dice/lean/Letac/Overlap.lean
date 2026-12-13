module

public import Letac.TwoFour

@[expose] public section
noncomputable section
namespace Letac.Grid.TwoFour

open Finset
variable {A B : Die} {x X y n r Y : ℤ} (s : TwoFour A B x X y n r Y)

/-- The common weight is forced by the two cross totals and the two inner totals. -/
theorem balance {a c d e : ℝ} (ha : 0 < a ∧ a < 1)
    (l : a*(1-c)+d+e=1) (u : c*(1-a)+d+e=1)
    (v : a*d+e+(1-c)=1) (w : a*e+d+(1-c)=1) :
    c = a ∧ d = 1-a ∧ e = 1-a ∧ 2*(1-a) < 1 ∧ 1 < 3*(1-a) := by
  have hc : c = a := by linarith
  subst c
  have hd : d = e := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (1-a)*(d-e)=0 by linarith)).resolve_left (sub_pos.mpr ha.2).ne'
  subst e
  have hp : a*a+a-1=0 := by
    apply (mul_eq_zero.mp (show (1-a)*(a*a+a-1)=0 by
      linarith [congrArg ((1+a)* ·) l])).resolve_left
    exact (sub_pos.mpr ha.2).ne'
  have he : d = 1-a := by linarith
  have ht : 1/2 < a := by nlinarith [mul_lt_of_lt_one_right ha.1 ha.2]
  exact ⟨rfl,he,he,by linarith,by nlinarith⟩

include s

theorem double {z : ℤ} (hn : A.indicator (z-n) = 1) (hr : A.indicator (z-r) = 1)
    (hc : A.weight X = A.weight x) (hd : B.weight n = B.weight y)
    (he : B.weight r = B.weight y) (hf : B.weight Y = B.weight y)
    (hl : 2*B.weight y < 1) (hu : 1 < 3*B.weight y) :
    z-x ∈ B.light ∨ z-X ∈ B.light := by
  by_contra! h
  have hq := s.expand _ (s.withUnit s.hn hn)
  rw [s.unif.swap.coeff _ h.1,s.unif.swap.coeff _ h.2,hn,hr,hc,hd,he,hf] at hq
  have hb := s.left
  have hp := s.unif.fraction s.hx
  rcases B.indicator_cases (z-x) with e|e <;> rcases B.indicator_cases (z-X) with f|f <;>
    rcases A.indicator_cases (z-y) with g|g <;> rcases A.indicator_cases (z-Y) with k|k <;>
      rw [e,f,g,k] at hq <;> linarith

theorem noOverlap
    (e0 : x+n ≠ X+y) (e1 : x+r ≠ X+y) (e2 : x+r ≠ X+n)
    (e3 : x+Y ≠ X+n) (e4 : x+Y ≠ X+r)
    (u8 : A.indicator (x+n-r) = 1) (u9 : A.indicator (x+n-Y) = 1)
    (u13 : A.indicator (x+r-n) = 1) (u15 : A.indicator (x+r-Y) = 1)
    (u19 : A.indicator (x+Y-n) = 1) (u20 : A.indicator (x+Y-r) = 1)
    (u25 : A.indicator (X+y-n) = 1) (u26 : A.indicator (X+y-r) = 1)
    (u30 : A.indicator (X+n-y) = 1) (u32 : A.indicator (X+n-r) = 1)
    (u36 : A.indicator (X+r-y) = 1) (u37 : A.indicator (X+r-n) = 1) : False := by
  have l₁ := s.xX
  have l₂ := s.yn
  have l₃ := s.nr
  have l₄ := s.rY
  have spans := s.spans
  have hy : B.weight y = 1-A.weight x := by linarith [s.left]
  have hY : B.weight Y = 1-A.weight X := by linarith [s.right]
  have top : A.weight x * (1-A.weight X) + B.weight n + B.weight r = 1 := by
    have h := s.equation s.hx s.hY
    rw [show x+Y-x=Y by omega,Die.coeff_light s.hY,
      s.unif.swap.coeff (x+Y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
      show x+Y-X=Y+x-X by omega,s.b1 _ s.hx,s.a0 _ s.hY,u19,u20,
      show x+Y-Y=x by omega,Die.indicator_light s.hx,hY] at h
    linarith
  have bot : A.weight X * (1-A.weight x) + B.weight n + B.weight r = 1 := by
    have h := s.equation s.hX s.hy
    rw [show X+y-X=y by omega,Die.coeff_light s.hy,
      s.unif.swap.coeff (X+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
      show X+y-x=y+X-x by omega,s.b0 _ s.hX,s.a1 _ s.hy,u25,u26,
      show X+y-y=X by omega,Die.indicator_light s.hX,hy] at h
    linarith
  have mid₁ : A.weight x * B.weight n + B.weight r + (1-A.weight X) = 1 := by
    have hv : B.indicator (x+n-X) = 0 :=
      (B.indicator_cases _).resolve_right (separate s.unif s.hx s.hr (by omega) u37)
    have h := s.equation s.hx s.hn
    rw [show x+n-x=n by omega,Die.coeff_light s.hn,
      s.unif.swap.coeff (x+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
      hv,s.a0 _ s.hn,u8,u9,show x+n-n=x by omega,Die.indicator_light s.hx,hY] at h
    linarith
  have mid₂ : A.weight x * B.weight r + B.weight n + (1-A.weight X) = 1 := by
    have hv : B.indicator (x+r-X) = 0 :=
      (B.indicator_cases _).resolve_right (separate s.unif s.hx s.hn (by omega) u32)
    have h := s.equation s.hx s.hr
    rw [show x+r-x=r by omega,Die.coeff_light s.hr,
      s.unif.swap.coeff (x+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
      hv,s.a0 _ s.hr,u13,u15,show x+r-r=x by omega,Die.indicator_light s.hx,hY] at h
    linarith
  obtain ⟨hc,hd,he,hl,hu⟩ := balance (s.unif.fraction s.hx) top bot mid₁ mid₂
  rw [hc,← hy] at hY
  rw [← hy] at hd he hl hu
  have aux (z : ℤ) (a : A.indicator (z-n) = 1) (b : A.indicator (z-r) = 1) :=
    s.double a b hc hd he hY hl hu
  have h₁ := aux (x+n+r-Y) (by rwa [show x+n+r-Y-n=x+r-Y by omega])
    (by rwa [show x+n+r-Y-r=x+n-Y by omega])
  have h₂ := aux (X+n+r-y) (by rwa [show X+n+r-y-n=X+r-y by omega])
    (by rwa [show X+n+r-y-r=X+n-y by omega])
  rw [s.bl] at h₁ h₂
  simp only [mem_insert,mem_singleton] at h₁ h₂
  have hs : n+r = y+Y := by omega
  let z := x+n-Y+y
  have h₀ : A.indicator (z-y) = 1 := by rwa [show z-y=x+n-Y by dsimp [z];omega]
  have h₃ : A.indicator (X+r-y) = 1 := u36
  have hv (w : ℤ) (hw : w = x ∨ w = X) : B.coeff (z-w) = 0 := by
    have hn : z-w ∉ B.light := by
      rw [s.bl];simp only [mem_insert,mem_singleton];dsimp [z];omega
    rw [s.unif.swap.coeff _ hn]
    apply (B.indicator_cases _).resolve_right
    intro h
    rcases hw with rfl|rfl
    · exact separate s.unif s.hX s.hy (by dsimp [z];omega) h₃ h
    · exact separate s.unif s.hx s.hy (by dsimp [z];omega) h₃ h
  have h := s.expand _ (s.withUnit s.hy h₀)
  rw [hv _ (Or.inl rfl),hv _ (Or.inr rfl),hd,he,hY,h₀] at h
  rcases A.indicator_cases (z-n) with p|p <;> rcases A.indicator_cases (z-r) with q|q <;>
    rcases A.indicator_cases (z-Y) with w|w <;> rw [p,q,w] at h <;> linarith only [h,hl,hu]

end Letac.Grid.TwoFour

