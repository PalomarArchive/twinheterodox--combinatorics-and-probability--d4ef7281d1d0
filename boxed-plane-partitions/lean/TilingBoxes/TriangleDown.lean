module

public import TilingBoxes.Triangle

@[expose] public section
noncomputable section
namespace TilingBoxes

variable {a b c t i : ℕ}

def pushRows (a b c : ℕ) : (RightTriangle a b c →₀ ℤ) →ₗ[ℤ] Presented a b c :=
  (relations a b c).mkQ.comp
    (Finsupp.linearCombination ℤ (fun r : RightTriangle a b c ↦ trail a r.val.1 r.val.2))

theorem push_mark (ht : t ≤ b + c) (hi : i < a + b) (hl : t ≤ c + i) :
    pushRows a b c (mark a b c t i) = (relations a b c).mkQ (trail a t i) := by
  by_cases hx : i < a+t
  · by_cases hh : t < b+c
    · rw [mark,dite_eq_left ⟨hh,hx,hi,hl⟩,pushRows,LinearMap.comp_apply,
        Finsupp.linearCombination_single,one_smul]
    have he : t = b+c := by omega
    subst t
    let j : Fin a := ⟨i-b,by omega⟩
    have hij : i = b+j.val := by dsimp [j];omega
    rw [mark,dite_eq_right (by omega),map_zero,hij,trail_end,map_smul]
    have hz : (relations a b c).mkQ (column a b c j) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_range_self j))
    rw [hz,smul_zero]
  rw [mark,dite_eq_right (by omega),trail_out (by omega),map_zero,map_zero]

theorem push_placement (z : LeftTriangle a b c) : pushRows a b c (placement a b c z) = 0 := by
  obtain ⟨⟨t,i⟩,h⟩ := z
  change 0 < t ∧ t ≤ b+c ∧ i < a+t ∧ i < a+b ∧ t ≤ c+i at h
  obtain _|t := t
  · omega
  change pushRows a b c (mark a b c (t+1) i + mark a b c t i +
    (if i = 0 then 0 else mark a b c t (i-1))) = 0
  rw [map_add,map_add,push_mark (by omega) (by omega) (by omega),
    push_mark (by omega) (by omega) (by omega)]
  have hz := congrArg (relations a b c).mkQ (trail_recurrence a t i)
  rw [map_add,map_add,map_zero] at hz
  split
  · rename_i hi
    rw [ite_eq_left hi,map_zero] at hz
    rwa [map_zero]
  · rename_i hi
    rw [ite_eq_right hi] at hz
    rwa [push_mark (by omega) (by omega) (by omega)]

def down (a b c : ℕ) : TriangleGroup a b c →ₗ[ℤ] Presented a b c :=
  (neighbors a b c).liftQ (pushRows a b c) (by
    rw [neighbors,Submodule.span_le]
    rintro _ ⟨z,rfl⟩
    exact push_placement z)

end TilingBoxes
