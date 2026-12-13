module

public import LetacRolls.Catalog

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Expr Finset
open scoped Classical

def evalQuadratic (v : Triple) (a : ℝ) := (v.1:ℝ) + v.2.1*a + v.2.2*a^2

/-- A cubic together with two additional normalized weights of the second die.
No restriction on the multiplicities of sums or differences is imposed. -/
def impossiblePalette (x : Palette) :=
  ∀ (A B : Die) (a : ℝ), uniform A B → a^3 + evalQuadratic x.1 a = 0 →
    A.values = {a} → B.values = {1-a, evalQuadratic x.2.1 a, evalQuadratic x.2.2 a} →
    B.values.card = 3 → False

theorem class_bound {A B : Die} (h : uniform A B) :
    (classes A).card ≤ A.values.card + 1 := by
  have hs : classes A ⊆ (insert 1 A.values).image (fun x ↦ x*A.p (base A)) := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨_,h.value hi,div_mul_cancel₀ _ (A.pos _ (min'_mem ..)).ne'⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_insert_le ..))

theorem three_distinct {u v w : ℝ} (h : (insert u ({v,w} : Finset ℝ)).card = 3) :
    v ≠ u ∧ w ≠ u ∧ w ≠ v := by
  have hv : u ∉ ({v,w} : Finset ℝ) := by
    intro hm
    rw [insert_eq_of_mem hm] at h
    have hh : 3 ≤ 2 := by rw [← h];exact card_le_two
    omega
  simp only [mem_insert,mem_singleton,not_or] at hv
  refine ⟨Ne.symm hv.1,Ne.symm hv.2,?_⟩
  intro he
  subst w
  rw [insert_eq_of_mem (mem_singleton_self v)] at h
  have hh : 3 ≤ 2 := by rw [← h];exact card_le_two
  omega

theorem impossible_of_blocked (x : Palette) (hx : blocked x) : impossiblePalette x := by
  intro A B a h hp ha hb hc
  have hn : ¬A.fair := by
    intro hf
    have hm : a ∈ A.values := by simp [ha]
    obtain ⟨i,hi,_⟩ := mem_image.mp hm
    exact (card_pos.mpr ⟨i,hi⟩).ne' (A.fair_iff.mp hf)
  obtain ⟨b,⟨s⟩⟩ := small h ((class_bound h).trans (by simp [ha]))
    ((class_bound h.swap).trans (by simp [hc])) hn
  have eq : b = a := by
    have hm : A.weight s.firstA ∈ A.values := mem_image_of_mem _ s.lightA
    simpa [ha,s.value _ s.lightA] using hm
  subst b
  have hl : Law a (cubic x.1) := by
    refine ⟨Or.inl ⟨rfl,rfl⟩,?_,s.indep,by simpa [s.value _ s.lightA] using h.fraction s.lightA⟩
    simpa [atReal,cubic,evalQuadratic,add_comm] using hp
  refine hx s ?_ hl
  have he (v : Triple) : atReal a (quadratic v) = evalQuadratic v a := by
    simp [atReal,quadratic,evalQuadratic]
  simp only [← he] at hb
  obtain ⟨h₁,h₂,h₃⟩ := three_distinct (hb ▸ hc : (insert (1-a)
    ({atReal a (quadratic x.2.1),atReal a (quadratic x.2.2)} : Finset ℝ)).card = 3)
  have hd : atReal a (quadratic x.2.2) ∈ B.values := by simp [hb]
  have nz : quadratic x.2.2 ≠ zero := by
    intro heq
    have hh := (h.swap.values_range hd).1
    simp [heq] at hh
  refine ⟨⟨rfl,rfl,rfl⟩,by simp [hb],h₁,fun _ ↦ ⟨hd,h₂,h₃⟩,?_⟩
  intro j hj
  have hm : B.weight j ∈ B.values := mem_image_of_mem _ hj
  simpa [hb,nz] using hm

theorem unrestricted_tables :
    catalog.Nodup ∧ catalog.length = 159 ∧
    ∃ L : List Palette, L.Sublist catalog ∧ L.length = 123 ∧ ∀ x ∈ L, impossiblePalette x :=
  ⟨size.1,size.2.1,rejected,List.sublist_append_left ..,size.2.2,
    fun x h ↦ impossible_of_blocked x (rejection x h)⟩

end Letac.Rolls
