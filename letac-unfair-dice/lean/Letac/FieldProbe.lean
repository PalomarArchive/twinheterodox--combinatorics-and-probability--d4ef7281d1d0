module

public import Letac.FieldLine
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section
noncomputable section
namespace Letac
open Finset

namespace Fields

variable {E : Type} [Field E] [Algebra E ℝ]
variable {b : ℤ → ℝ} {t u : ℤ} {a c w : ℝ} {j : ℕ}

/-- The coordinate of the highest power among the first j+1 powers. -/
structure Probe (E : Type) [Field E] [Algebra E ℝ] (w : ℝ) (j : ℕ) where
  f : ℝ →ₗ[E] ℝ
  low : ∀ i : ℕ, i < j → f (w^i) = 0
  top : f (w^j) = 1

theorem probe_exists (hj : j < (minpoly E w).natDegree) : Nonempty (Probe E w j) := by
  let i : Fin (minpoly E w).natDegree := ⟨j,hj⟩
  have hn := (linearIndependent_pow (K:=E) w).notMem_span i
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  have h : f (w^j) ≠ 0 := hf
  let g := (Algebra.linearMap E ℝ).comp ((f (w^j))⁻¹ • f)
  have eq (x) : g x = algebraMap E ℝ ((f (w^j))⁻¹ * f x) := rfl
  refine ⟨⟨g,?_,by rw [eq,inv_mul_cancel₀ h,map_one]⟩⟩
  intro k hl
  have he : f (w^k) = 0 := by
    apply hk
    let l : Fin (minpoly E w).natDegree := ⟨k,hl.trans hj⟩
    have ne : l ≠ i := fun e => hl.ne (congrArg Fin.val e)
    exact Submodule.subset_span ⟨l,show l ∉ ({i} : Set (Fin (minpoly E w).natDegree)) from ne,rfl⟩
  rw [eq,he,mul_zero,map_zero]

def Probe.prev (P : Probe E w (j+1)) : Probe E w j where
  f := P.f.comp (LinearMap.mulLeft E w)
  low i h := by
    change P.f (w*w^i) = 0
    rw [← pow_succ',P.low _ (by omega)]
  top := by
    change P.f (w*w^j) = 1
    rw [← pow_succ',P.top]

theorem Probe.one (P : Probe E w j) (h : 0 < j) : P.f 1 = 0 := by
  simpa using P.low 0 h

theorem Probe.const (P : Probe E w j) (z : ℤ) : P.f z = z * P.f 1 := by
  simpa using map_zsmul P.f z (1:ℝ)

theorem apply_relation (R : Relation b t u a c) (φ : ℝ →ₗ[E] ℝ) (k : ℤ) :
    ∃ z : ℤ, φ (b k) + (∑ i ∈ R.S, φ (b (k-R.step i))) +
      φ (a*b (k-t)) + φ (c*b (k-u)) = φ z := by
  obtain ⟨z,hz⟩ := R.convolution k
  exact ⟨z,by simpa only [map_add,map_sum] using congrArg φ hz⟩

def Relation.swap (R : Relation b t u a c) : Relation b u t c a where
  S := R.S
  step := R.step
  positive := R.positive
  ht := R.hu
  hu := R.ht
  start := R.start
  below := R.below
  convolution k := by
    obtain ⟨z,hz⟩ := R.convolution k
    exact ⟨z,by linarith only [hz]⟩

/-- The coefficient at t introduces the first copy of w. -/
structure Pivot (E : Type) [Field E] [Algebra E ℝ] (t u : ℤ) (w a c r : ℝ) where
  x : ℝ
  y : ℝ
  s : ℝ
  nonzero : r ≠ 0
  late : s = 0 ∨ t < u
  first : ∀ (φ : ℝ →ₗ[E] ℝ) v, φ (a*v) = x * φ v + r * φ (w*v)
  second : ∀ (φ : ℝ →ₗ[E] ℝ) v, φ (c*v) = y * φ v + s * φ (w*v)

end Fields
end Letac
