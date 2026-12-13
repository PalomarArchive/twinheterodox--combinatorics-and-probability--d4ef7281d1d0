module

public import LetacRolls.Certificate
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset Polynomial
open scoped ComplexConjugate

theorem ortho {n : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z n) {i j : ℕ} (hi : i<n) (hj : j<n) :
    (∑ k ∈ range n, (z^k)^i * conj ((z^k)^j)) = if i=j then (n:ℂ) else 0 := by
  let t := z^i * conj (z^j)
  have aux (i k : ℕ) : (z^k)^i = (z^i)^k := by rw [← pow_mul,← pow_mul,mul_comm]
  have he : ∀ k : ℕ, (z^k)^i * conj ((z^k)^j) = t^k := by
    intro k
    rw [aux i k,aux j k,map_pow,show t=z^i * conj (z^j) from rfl,mul_pow]
  simp_rw [he]
  have norm : z^j*conj (z^j) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hz.norm'_eq_one (by omega)]
    simp
  split
  · rename_i eq
    have : t=1 := by unfold t;rw [eq,norm]
    simp [this]
  rename_i ne
  have ht : t≠1 := by
    intro h
    have h₀ : conj (z^j) ≠ 0 := by intro h';rw [h',mul_zero] at norm;exact zero_ne_one norm
    exact ne (hz.pow_inj hi hj (mul_right_cancel₀ h₀ (h.trans norm.symm)))
  have hp : t^n = 1 := by
    unfold t
    rw [mul_pow,← map_pow,← pow_mul,mul_comm i, pow_mul,hz.pow_eq_one,
      ← pow_mul,mul_comm j,pow_mul,hz.pow_eq_one]
    simp
  exact (mul_eq_zero.mp (by rw [geom_sum_mul,hp,sub_self] :
    (∑ k ∈ range n, t^k)*(t-1)=0)).resolve_right (sub_ne_zero.mpr ht)

def wave (B : Die) (f : ℤ → ℚ) (z : ℂ) := aeval z (mask B f)

theorem expand_wave (B : Die) (f : ℤ → ℚ) (z : ℂ) :
    wave B f z = ∑ i ∈ B.labels, (f i:ℂ)*z^(i-base B).toNat := by
  simp [wave,mask,Encoding.encode,Polynomial.aeval_monomial]

theorem discrete {n : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z n) (B : Die)
    (hn : ∀ i ∈ B.labels, (i-base B).toNat < n) (f g : ℤ → ℚ) :
    (∑ k ∈ range n, wave B f (z^k) * conj (wave B g (z^k))) =
      (n:ℂ) * ∑ i ∈ B.labels, (f i:ℂ)*(g i:ℂ) := by
  simp only [expand_wave,map_sum,map_mul,map_ratCast,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  have ev (i) (hi : i ∈ B.labels) (j) (hj : j ∈ B.labels) :
      (∑ k ∈ range n, (f i:ℂ)*(z^k)^(i-base B).toNat *
        ((g j:ℂ)*conj ((z^k)^(j-base B).toNat))) =
      (f i:ℂ)*(g j:ℂ)*(if i=j then (n:ℂ) else 0) := by
    have hl : base B ≤ i := B.labels.min'_le _ hi
    have hl' : base B ≤ j := B.labels.min'_le _ hj
    have orth := ortho hz (hn i hi) (hn j hj)
    simp only [show ((i-base B).toNat=(j-base B).toNat) = (i=j) by apply propext;omega] at orth
    rw [← orth,mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [sum_eq_single_of_mem i hi]
  · rw [ev i hi i hi,ite_eq_left rfl,mul_comm]
  intro j hj hne
  rw [ev j hj i hi,ite_eq_right hne,mul_zero]

end Letac.Rolls
