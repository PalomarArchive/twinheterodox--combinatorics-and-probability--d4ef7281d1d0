module

public import LetacRolls.Degree

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset

/-- An unordered representation, with no other representation even allowing repetition. -/
def uniqueRoll (B : Die) (x y : ℤ) := pairs B B (x+y) = {(x,y),(y,x)}

variable {A B : Die} {x y : ℤ} {a : ℝ}

theorem Chart.identity (c : Chart A a) (h : uniform A B)
    (hx : x ∈ B.labels) (hy : y ∈ B.labels) {f g : Probe} (hf : f 1 = 0) (hg : g 1 = 0) :
    ∑ t ∈ pairs B B (x+y), f (B.weight t.1) * g (a*B.weight t.2) =
    ∑ t ∈ pairs B B (x+y), g (B.weight t.1) * f (a*B.weight t.2) := by
  have hk : base B + base B ≤ x+y := add_le_add (B.labels.min'_le _ hx) (B.labels.min'_le _ hy)
  have he := congrArg (fun p : Polynomial ℚ ↦ p.coeff (x+y-(base B + base B)).toNat)
    (c.symmetry h hf hg)
  simp only [project,convolution B B _ _ hk,shift_apply] at he
  exact he

theorem Chart.diagonal (c : Chart A a) (h : uniform A B) (hx : x ∈ B.labels)
    (hu : uniqueRoll B x x) : collinear a (B.weight x) := by
  intro f g hf hg
  simpa [show pairs B B (x+x) = {(x,x)} by simpa [uniqueRoll] using hu]
    using c.identity h hx hx hf hg

theorem Chart.mixed (c : Chart A a) (h : uniform A B) (hx : x ∈ B.labels) (hy : y ∈ B.labels)
    (hne : x ≠ y) (hu : uniqueRoll B x y) : cross a (B.weight x) (B.weight y) := by
  intro f g hf hg
  simpa [show pairs B B (x+y) = {(x,y),(y,x)} from hu,hne]
    using c.identity h hx hy hf hg

theorem chart_of_unfair (h : uniform A B) (hd : dimension A ≤ 2)
    (hn : ¬B.fair) : ∃ a, Nonempty (Chart A a) := by
  have ha : ¬A.fair := fun hf ↦ hn (h.fair_iff.mp hf)
  rw [A.fair_iff] at ha
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero ha)
  exact ⟨_,chart h hd (mem_filter.mp hi).1 (light_irrational h hi)⟩

theorem second_representation (h : uniform A B) (hd : dimension A ≤ 2)
    (hx : x ∈ B.labels) (hy : y ∈ B.labels) (hm : ∀ i ∈ B.labels, B.p i ≤ B.p x)
    (hl : B.p y < B.p x) : ¬uniqueRoll B x y ∨ ¬uniqueRoll B y y := by
  obtain ⟨a,⟨c⟩⟩ := chart_of_unfair h hd (fun hf ↦ hl.ne (hf y hy x hx))
  have hu : B.weight x = 1 := by
    apply h.swap.unit hx
    intro hh
    obtain ⟨_,z,hz,hp⟩ := mem_filter.mp hh
    exact hp.not_ge (hm z hz)
  have hir := light_irrational h.swap (mem_filter.mpr ⟨hy,x,hx,hl⟩)
  by_contra! hh
  have he := c.mixed h hx hy (by rintro rfl;exact lt_irrefl _ hl) hh.1
  rw [hu] at he
  have hn := (h.swap.weight_range hy).1.ne'
  exact hir (c.basis.inverse_pair hn (he.one c.basis) ((c.diagonal h hy hh.2).inverse c.basis hn))

theorem probability_ratio (h : uniform A B) (hd : dimension A ≤ 2)
    (hx : x ∈ B.labels) (hy : y ∈ B.labels) (hne : x ≠ y)
    (hxx : uniqueRoll B x x) (hxy : uniqueRoll B x y) (hyy : uniqueRoll B y y) :
    ∃ q : ℚ, (q:ℝ) = B.p x / B.p y := by
  by_cases hf : B.fair
  · exact ⟨1,by rw [Rat.cast_one,hf x hx y hy,div_self (B.pos y hy).ne']⟩
  obtain ⟨a,⟨c⟩⟩ := chart_of_unfair h hd hf
  have hb := (B.pos _ (min'_mem _ B.nonempty)).ne'
  rw [← div_div_div_cancel_right₀ hb]
  exact (c.mixed h hx hy hne hxy).ratio c.basis (h.swap.weight_range hx).1
    (h.swap.weight_range hy).1 (c.diagonal h hx hxx) (c.diagonal h hy hyy)

end Letac.Rolls
