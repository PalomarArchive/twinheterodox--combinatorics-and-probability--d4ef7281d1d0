module

public import LetacRolls.Powers
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset Polynomial Matrix
open scoped Classical

def classes (B : Die) := B.labels.image B.p

/-- One polynomial for each nonempty class of equal probabilities. -/
def classMask (B : Die) (w : ↥(classes B)) : ℚ[X] :=
  ∑ i ∈ B.labels with B.p i = w.val, (monomial (i-base B).toNat (1:ℚ))

def rowOf (B : Die) (f : Probe) (w : ↥(classes B)) := f (w.val / B.p (base B))

def combine {ι : Type} [Fintype ι] (V : ι → ℚ[X]) (r : ι → ℚ) := ∑ i, C (r i) * V i

theorem assemble (B : Die) (f : Probe) : combine (classMask B) (rowOf B f) = project B f := by
  let g (w : ℝ) := C (f (w / B.p (base B))) *
    ∑ i ∈ B.labels with B.p i = w, monomial (i-base B).toNat (1:ℚ)
  change ∑ w ∈ (classes B).attach, g w.val = _
  rw [sum_attach (classes B) g] -- convert to a sum on the original finset
  unfold project mask Encoding.encode
  rw [← sum_fiberwise_of_maps_to (g:=B.p) (t:=classes B)
    (fun i hi ↦ mem_image_of_mem _ hi)]
  refine sum_congr rfl fun w hw ↦ ?_
  dsimp only [g]
  rw [mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [C_mul_monomial,mul_one,Die.weight,(mem_filter.mp hi).2]
  rfl

variable {A B : Die} {a : ℝ} {d : ℕ}

theorem Chart.spans (c : Chart A a) (h : uniform A B) {f : Probe}
    (hf : rowOf B f = 0) (k : ℕ) : f (a^k) = 0 := by
  apply c.zero_power h
  rw [← assemble,hf]
  simp [combine]

def Last.rows (l : Last a d) (B : Die) : Matrix (Fin d) ↥(classes B) ℚ :=
  Matrix.of (fun i ↦ rowOf B (l.atIndex i))

theorem Last.independent (l : Last a d) (c : Chart A a) (h : uniform A B) :
    LinearIndependent ℚ (l.rows B).row := by
  classical
  refine Fintype.linearIndependent_iff.mpr ?_
  intro u he j
  by_contra hn
  let s := univ.filter (fun i ↦ u i ≠ 0)
  have hs : s.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  let t := s.max' hs
  have ht : u t ≠ 0 := (mem_filter.mp (max'_mem _ hs)).2
  have hr : rowOf B (∑ i, u i • l.atIndex i) = 0 := by
    funext w
    simpa [rowOf,rows,Matrix.row,Finset.sum_apply,LinearMap.sum_apply]
      using congrFun he w
  have hh := c.spans h hr (d-1-t.val)
  rw [LinearMap.sum_apply,sum_eq_single t] at hh
  · simp only [LinearMap.smul_apply,smul_eq_mul,atIndex,shift_apply,← pow_add,
      show t.val + (d-1-t.val) = d-1 by omega] at hh
    exact mul_ne_zero ht l.top hh
  · intro i _ hi
    by_cases h₀ : u i=0
    · simp [h₀]
    have lt : i < t := lt_of_le_of_ne (s.le_max' i (mem_filter.mpr ⟨mem_univ _,h₀⟩)) hi
    simp only [LinearMap.smul_apply,smul_eq_mul,atIndex,shift_apply,← pow_add,
      l.below _ (show i.val + (d-1-t.val)+1 < d by omega),mul_zero]
  simp

end Letac.Rolls
