module

public import Letac.FieldCount

@[expose] public section
noncomputable section
namespace Letac
open Finset

namespace Fields
variable {A B : Die} {x y : ℤ} {t u : ℤ} {a c : ℝ} {v r : ℚ}

theorem orientation (A : Die) (hne : x ≠ y) :
    ∃ d : Bool, dist d A x < dist d A y ∧ dist (!d) A y < dist (!d) A x := by
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact ⟨true,by simp [dist,hl]⟩
  · exact ⟨false,by simp [dist,hl]⟩

theorem fixed_base (a : ℝ) : fixed (IntermediateField.adjoin ℚ {a}) a := by
  intro f x
  let z : IntermediateField.adjoin ℚ {a} := ⟨a,IntermediateField.mem_adjoin_simple_self ℚ a⟩
  simpa only [Algebra.smul_def,IntermediateField.algebraMap_apply,z] using f.map_smul z x

theorem no_rat (h : uniform A B) (hx : x ∈ A.light) : ∀ q : ℚ, A.weight x ≠ (q:ℝ) :=
  not_fraction (integral h (mem_filter.mp hx).1) (h.fraction hx).1 (h.fraction hx).2

theorem relative_bound (A B : Die) (h : uniform A B) (x y : ℤ) (hne : x ≠ y)
    (hs : A.light = {x,y})
    (hd : 1 < (minpoly (IntermediateField.adjoin ℚ {A.weight x}) (A.weight y)).natDegree) :
    2 * (minpoly (IntermediateField.adjoin ℚ {A.weight x}) (A.weight y)).natDegree ≤
      B.light.card := by
  obtain ⟨d,hl,_⟩ := orientation A hne
  obtain ⟨R⟩ := line_relation h hs hne d
  obtain ⟨S⟩ := line_relation h hs hne (!d)
  have hx : x ∈ A.light := by simp [hs]
  let D := (minpoly (IntermediateField.adjoin ℚ {A.weight x}) (A.weight y)).natDegree
  change 1 < D at hd
  have hb := count_two h R.swap S.swap hl (fixed_base _) (no_rat h hx)
    (show 0 < D-1 by omega) (show D-1 < D by omega)
  change 2 * D ≤ _
  omega

theorem affine_eval (he : c = (v:ℝ)+r*a) (f : ℝ →ₗ[ℚ] ℝ) (z : ℝ) :
    f (c*z) = v*f z + r*f (a*z) := by
  rw [he,add_mul,mul_assoc,map_add,← Rat.smul_def,← Rat.smul_def,
    map_smul,map_smul,Rat.smul_def,Rat.smul_def]

def left (he : c = (v:ℝ)+r*a) (hl : t < u) : Pivot ℚ t u a a c 1 where
  x := 0
  y := v
  s := r
  nonzero := one_ne_zero
  late := Or.inr hl
  first := by intros;ring
  second := affine_eval he

def right (he : c = (v:ℝ)+r*a) (hl : t < u) (hr : r ≠ 0) : Pivot ℚ t u a c a r where
  x := v
  y := 0
  s := 1
  nonzero := by exact_mod_cast hr
  late := Or.inr hl
  first := affine_eval he
  second := by intros;ring

theorem affine_bound (A B : Die) (h : uniform A B) (x y : ℤ) (hne : x ≠ y)
    (hs : A.light = {x,y}) (v r : ℚ) (he : A.weight y = (v:ℝ)+r*A.weight x) :
    2 * (minpoly ℚ (A.weight x)).natDegree ≤ B.light.card + 3 := by
  have hr : r ≠ 0 := by
    rintro rfl
    apply no_rat h (show y ∈ A.light by simp [hs]) v
    simpa using he
  obtain ⟨d,hl,hr'⟩ := orientation A hne
  obtain ⟨R⟩ := line_relation h hs hne d
  obtain ⟨S⟩ := line_relation h hs hne (!d)
  have L := ray R (left he hl)
  have H := ray S.swap (right he hr' hr)
  let D := (minpoly ℚ (A.weight x)).natDegree
  change 2 * D ≤ _
  by_cases hd : D = 0
  · omega
  have hJ : D-1 < D := by omega
  have hc := L.limit H hJ
  have hu := card_le_card (union_subset (L.light h hJ) (H.light h hJ))
  have hk := card_union_add_card_inter (places d B (dist d A x) (D-1))
    (places (!d) B (dist (!d) A y) (D-1))
  rw [L.size,H.size] at hk
  omega

end Fields
end Letac
