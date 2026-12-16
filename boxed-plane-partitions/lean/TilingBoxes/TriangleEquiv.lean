module

public import TilingBoxes.TriangleUp

@[expose] public section
noncomputable section
namespace TilingBoxes
variable {a b c : ℕ}

theorem down_up_single (b c : ℕ) (i : Fin a) :
    down a b c (pushStart a b c (Pi.single i 1)) = (relations a b c).mkQ (Pi.single i 1) := by
  rw [push_single,map_smul]
  change (-1:ℤ)^i.val • pushRows a b c (mark a b c 0 i.val) = _
  rw [push_mark (by omega) (by omega) (by omega),trail_start,map_smul,double_sign]

theorem down_up (x : Presented a b c) : down a b c (up a b c x) = x := by
  obtain ⟨v,rfl⟩ := (relations a b c).mkQ_surjective x
  change down a b c (pushStart a b c v) = (relations a b c).mkQ v
  have he : v = ∑ i : Fin a, v i • (Pi.single i 1 : Fin a → ℤ) := by
    ext i; simp [Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,map_smul,down_up_single]

theorem up_down_single (z : RightTriangle a b c) :
    up a b c (pushRows a b c (Finsupp.single z 1)) =
      (neighbors a b c).mkQ (Finsupp.single z 1) := by
  rw [pushRows,LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul]
  change pushStart a b c (trail a z.val.1 z.val.2) = _
  obtain ⟨⟨t,i⟩,h⟩ := z
  change t < b+c ∧ i < a+t ∧ i < a+b ∧ t ≤ c+i at h
  exact (push_trail h.1.le h.2.2.1 h.2.2.2).trans (by rw [mark,dite_eq_left h])

theorem up_down (x : TriangleGroup a b c) : up a b c (down a b c x) = x := by
  have he : (up a b c).comp (pushRows a b c) = (neighbors a b c).mkQ := by
    apply Finsupp.lhom_ext
    intro z n
    have h : Finsupp.single z n = n • (Finsupp.single z (1:ℤ)) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [h,LinearMap.comp_apply,map_smul,map_smul,map_smul,up_down_single]
  obtain ⟨v,rfl⟩ := (neighbors a b c).mkQ_surjective x
  exact DFunLike.congr_fun he v

def triangleEquiv (a b c : ℕ) : TriangleGroup a b c ≃ₗ[ℤ] Presented a b c :=
  { down a b c with
    invFun := up a b c
    left_inv := up_down
    right_inv := down_up }

theorem triangle_presentation (a b c : ℕ) :
    Nonempty (TriangleGroup a b c ≃+ Presented a b c) := by
  exact ⟨(triangleEquiv a b c).toAddEquiv⟩

end TilingBoxes
