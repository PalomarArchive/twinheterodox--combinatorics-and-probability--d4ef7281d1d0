module

public import LetacRolls.Alphabet

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Polynomial Finset Expr

def fourthFree (a : ℝ) := ∀ u v w z : ℤ,
  (u:ℝ)+v*a+w*a^2+z*a^3 = 0 → u=0 ∧ v=0 ∧ w=0 ∧ z=0

structure Law (a : ℝ) (p : Expr) : Prop where
  shape : (p.o=0 ∧ p.n=1) ∨ (p.o=1 ∧ fourthFree a)
  root : atReal a p = 0
  basis : free a
  bounds : 0 < a ∧ a < 1

variable {A B : Die} {a : ℝ} {p : Expr}

theorem fourth_of_degree (hd : degreeOf a = 4) : fourthFree a := by
  intro u v w z he
  have h : LinearIndependent ℚ (fun i : Fin 4 ↦ a^i.val) := by
    have hl := linearIndependent_pow (K:=ℚ) a
    unfold degreeOf at hd
    rw [hd] at hl
    exact hl
  let g : Fin 4 → ℚ := ![(u:ℚ),v,w,z]
  have hn : ∑ i, g i • a^i.val = (0:ℝ) := by
    simpa [Fin.sum_univ_succ,g,Rat.smul_def,add_assoc] using he
  have hh := Fintype.linearIndependent_iff.mp h g hn
  simpa [g] using And.intro (hh 0) (And.intro (hh 1) (And.intro (hh 2) (hh 3)))

theorem Small.law (s : Small A B a) : ∃ p, Law a p := by
  have hi := (mem_filter.mp s.lightA).1
  have hv := s.value _ s.lightA
  have hf := s.eq.fraction s.lightA
  have hint := s.eq.integral hi
  rw [hv] at hf hint
  have hd := class_products s.eq (by
    have hle : (classes A).card ≤ 2 := by
      have hsub : classes A ⊆ {A.p (base A),A.p s.firstA} := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        rw [mem_insert,mem_singleton]
        have hn := (A.pos _ (min'_mem _ A.nonempty)).ne'
        by_cases hl : i ∈ A.light
        · right
          exact (div_left_inj₀ hn).mp ((s.value i hl).trans hv.symm)
        left
        exact (div_left_inj₀ hn).mp ((s.eq.unit hi hl).trans
          (s.eq.unit (min'_mem ..) (s.eq.maximal (least A B)).1).symm)
      exact (card_le_card hsub).trans (card_le_two)
    exact two_dim A hle) hi (light_irrational s.eq s.lightA)
  rw [hv] at hd
  have hl := hd.1
  have hu := hd.2.1.trans s.few
  unfold degreeOf at hl hu
  let q := minpoly ℤ a
  have ed : degreeOf a = q.natDegree := by
    rw [degreeOf,minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint,
      (minpoly.monic hint).natDegree_map]
  change 3 ≤ degreeOf a at hl
  change degreeOf a ≤ 4 at hu
  have hm : q.coeff q.natDegree = 1 := (minpoly.monic hint).coeff_natDegree
  refine ⟨⟨q.coeff 0,q.coeff 1,q.coeff 2,q.coeff 3,q.coeff 4⟩,?_,?_,s.indep,hf⟩
  · rcases (show q.natDegree=3 ∨ q.natDegree=4 by omega) with e|e
    · exact Or.inl ⟨coeff_eq_zero_of_natDegree_lt (by omega),e ▸ hm⟩
    exact Or.inr ⟨e ▸ hm,fourth_of_degree (ed.trans e)⟩
  have eq : aeval a q = 0 := minpoly.aeval ..
  rw [aeval_eq_sum_range' (show q.natDegree < 5 by omega)] at eq
  simpa [atReal,sum_range_succ,zsmul_eq_mul] using eq

end Letac.Rolls
