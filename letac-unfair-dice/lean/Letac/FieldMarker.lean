module

public import Letac.FieldLeading
public import Letac.FieldInput

@[expose] public section
noncomputable section
namespace Letac
open Finset

namespace Fields

variable {E : Type} [Field E] [Algebra E ℝ]
variable {b : ℤ → ℝ} {t u : ℤ} {a c w r : ℝ} {j : ℕ}

def fixed (E : Type) [Field E] [Algebra E ℝ] (c : ℝ) : Prop :=
  ∀ (φ : ℝ →ₗ[E] ℝ) v, φ (c*v) = c * φ v

def relative (hc : fixed E c) (t u : ℤ) (a : ℝ) : Pivot E t u a a c 1 where
  x := 0
  y := c
  s := 0
  nonzero := one_ne_zero
  late := Or.inl rfl
  first := by intros; ring
  second := by intro φ v; rw [hc φ,zero_mul,add_zero]

/-- The coordinate at jt+u differs from an integer by a nonzero
integer multiple of the first lighter weight c. -/
theorem marker (R : Relation b t u a c) (hu : u < t) (hc : fixed E c)
    (P : Probe E a j) :
    ∀ k : ℤ, k ≤ u → ∃ z : ℤ,
      P.f (b (j*t+k)) = z - (if k=u then (-1:ℝ)^j * (j+1) * c else 0) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
  obtain ⟨low,top⟩ := first_power R (relative hc t u a) P
  intro k
  induction k using Int.strongRec (m:=0) with
  | lt k hk =>
    intro _
    exact ⟨0,by rw [low _ (by omega),ite_eq_right (by have := R.hu; omega : k ≠ u)];simp⟩
  | ge k _ prev =>
    intro hk
    obtain ⟨z,hz⟩ := apply_relation R P.f (j*t+k)
    have hZ : ∃ q : ℤ, P.f z = ↑q := by
      rw [P.const]
      by_cases h : j=0
      · subst j
        have hh := P.top
        rw [pow_zero] at hh
        exact ⟨z,by rw [hh,mul_one]⟩
      exact ⟨0,by rw [P.one (by omega),mul_zero,Int.cast_zero]⟩
    obtain ⟨q,hq⟩ := hZ
    have hS (i) (hi : i ∈ R.S) :
        ∃ l : ℤ, P.f (b (j*t+k-R.step i)) = ↑l := by
      have hp := R.positive i hi
      obtain ⟨l,hl⟩ := prev (k-R.step i) (by omega) (by omega)
      rw [ite_eq_right (by omega : k-R.step i ≠ u),sub_zero,← add_sub_assoc] at hl
      exact ⟨l,hl⟩
    choose! f hf using hS
    have he : (∑ i ∈ R.S, P.f (b (j*t+k-R.step i))) = ↑(∑ i ∈ R.S, f i) := by
      rw [Int.cast_sum]
      exact sum_congr rfl hf
    have ht : ∃ v : ℤ, P.f (a*b (j*t+k-t)) =
        v + (if k=u then (-1:ℝ)^j * j * c else 0) := by
      cases j with
      | zero =>
        refine ⟨0,?_⟩
        simp [R.below (k-t) (by omega)]
      | succ i =>
        obtain ⟨v,hv⟩ := ih i (by omega) P.prev k hk
        refine ⟨v,?_⟩
        rw [show (↑(i+1:ℕ):ℤ)*t+k-t=i*t+k by push_cast;ring]
        change P.prev.f (b (i*t+k)) = _
        rw [hv,pow_succ,Nat.cast_succ]
        split <;> ring
    obtain ⟨v,hv⟩ := ht
    rw [hq,he,hv,hc P.f] at hz
    refine ⟨q-(∑ i ∈ R.S, f i)-v,?_⟩
    simp only [Int.cast_sub]
    by_cases e : k=u
    · rw [ite_eq_left e,show (j:ℤ)*t+k-u=j*t by omega,top] at hz
      rw [ite_eq_left e]
      linarith only [hz]
    · rw [ite_eq_right e,low (j*t+k-u) (by omega)] at hz
      rw [ite_eq_right e]
      linarith only [hz]

end Fields
end Letac
