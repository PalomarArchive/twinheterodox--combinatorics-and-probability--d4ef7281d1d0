module

public import LetacRolls.Double
public import Mathlib.RingTheory.PowerBasis

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset Polynomial

def degreeOf (a : ℝ) := (minpoly ℚ a).natDegree

variable {A B : Die} {a : ℝ} {d : ℕ}

theorem Chart.degree (c : Chart A a) (h : uniform A B) : 3 ≤ degreeOf a := by
  obtain ⟨i,hi,rfl⟩ := c.occurs
  have hint : IsIntegral ℚ (A.weight i) := (h.integral hi).tower_top
  let p := minpoly ℚ (A.weight i)
  by_contra! hn
  change p.natDegree < 3 at hn
  have eq : (aeval (A.weight i)) p = 0 := minpoly.aeval ..
  rw [aeval_eq_sum_range' hn] at eq
  simp only [sum_range_succ,sum_range_zero,zero_add,Rat.smul_def,pow_zero,pow_one,mul_one] at eq
  obtain ⟨h₀,h₁,h₂⟩ := c.basis _ _ _ eq
  apply minpoly.ne_zero hint
  change p = 0
  rw [as_sum_range' p 3 hn]
  simp [sum_range_succ,h₀,h₁,h₂]

structure Last (a : ℝ) (d : ℕ) where
  f : Probe
  below : ∀ k : ℕ, k+1 < d → f (a^k) = 0
  top : f (a^(d-1)) ≠ 0

theorem last_exists (hd : 0 < degreeOf a) : Nonempty (Last a (degreeOf a)) := by
  let i : Fin (degreeOf a) := ⟨degreeOf a - 1,by omega⟩
  have hn := (linearIndependent_pow (K:=ℚ) a).notMem_span i
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  refine ⟨⟨f,?_,hf⟩⟩
  intro k hl
  apply hk
  let j : Fin (degreeOf a) := ⟨k,by omega⟩
  have ne : j ≠ i := fun h ↦ (show k ≠ degreeOf a - 1 by omega) (congrArg Fin.val h)
  exact Submodule.subset_span ⟨j,show j ∉ ({i} : Set (Fin (degreeOf a))) from ne,rfl⟩

def Last.atIndex (l : Last a d) (i : Fin d) : Probe := shift (a^(i:ℕ)) l.f

theorem Chart.zero_power (c : Chart A a) (h : uniform A B) (f : Probe)
    (he : project B f = 0) (k : ℕ) : f (a^k) = 0 := by
  have hm : base B ∈ B.labels := min'_mem ..
  have hw := h.swap.unit hm (h.swap.maximal (least B A)).1
  have hz (g : Probe) (hg : project B g = 0) : g 1 = 0 := by
    have hr := Encoding.read (base:=base B) (fun _ hj ↦ B.labels.min'_le _ hj) hm
      (fun i ↦ g (B.weight i))
    change (project B g).coeff _ = g (B.weight (base B)) at hr
    rw [hg,coeff_zero,hw] at hr
    exact hr.symm
  induction k generalizing f with
  | zero => simpa using hz f he
  | succ k ih =>
    have hs := c.projection h (hz f he)
    rw [he,mul_zero,zero_add] at hs
    rw [pow_succ']
    exact ih _ ((mul_eq_zero.mp hs).resolve_left c.nonzero)

end Letac.Rolls
