module

public import TilingBoxes.TriangleEquiv
public import TilingBoxes.Exceptional
public import TilingBoxes.Minimum

@[expose] public section
noncomputable section
namespace TilingBoxes

theorem generated_equiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃ₗ[ℤ] H) {n : ℕ} (hg : Generated G n) : Generated H n := by
  obtain ⟨s,hs⟩ := hg
  refine ⟨e.toLinearMap ∘ s,?_⟩
  rw [Set.range_comp,← Submodule.map_span,hs,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.surjective

theorem triangle_generators (a b c n : ℕ) : Generated (TriangleGroup a b c) n ↔
    ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → level a b c (p^j) ≤ n := by
  rw [← presented_iff]
  exact ⟨generated_equiv (triangleEquiv a b c),generated_equiv (triangleEquiv a b c).symm⟩

theorem triangle_cyclic (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsAddCyclic (TriangleGroup a b c) ↔
    a = 1 ∨ b = 1 ∨ c = 1 ∨
    (a = 2 ∧ b = 2 ∧ c = 4) ∨ (a = 2 ∧ b = 4 ∧ c = 2) ∨ (a = 4 ∧ b = 2 ∧ c = 2) := by
  rw [← cyclic_classification a b c ha hb hc,cyclic_iff,cyclic_iff,triangle_generators,
    minimum_generators]

end TilingBoxes
