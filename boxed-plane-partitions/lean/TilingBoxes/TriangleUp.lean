module

public import TilingBoxes.TriangleDown

@[expose] public section
noncomputable section
namespace TilingBoxes
variable {a b c t i : ℕ}

theorem double_sign {M : Type*} [AddCommGroup M] (i : ℕ) (x : M) :
    (-1:ℤ)^i • ((-1:ℤ)^i • x) = x := by
  rw [smul_smul,← mul_pow]
  simp

def pushStart (a b c : ℕ) : (Fin a → ℤ) →ₗ[ℤ] TriangleGroup a b c :=
  Fintype.linearCombination ℤ fun j : Fin a ↦
    (-1:ℤ)^j.val • (neighbors a b c).mkQ (mark a b c 0 j.val)

theorem push_single (b c : ℕ) (j : Fin a) :
    pushStart a b c (Pi.single j 1) =
      (-1:ℤ)^j.val • (neighbors a b c).mkQ (mark a b c 0 j.val) := by
  rw [pushStart,Fintype.linearCombination_apply_single,one_smul]

theorem step_relation (ht : t + 1 ≤ b + c) (hx : i < a + (t + 1))
    (hi : i < a + b) (hl : t + 1 ≤ c + i) :
    (neighbors a b c).mkQ (mark a b c (t+1) i) +
      (neighbors a b c).mkQ (mark a b c t i) +
      (if i = 0 then 0 else (neighbors a b c).mkQ (mark a b c t (i-1))) = 0 := by
  let z : LeftTriangle a b c := ⟨(t+1,i),Nat.succ_pos _,ht,hx,hi,hl⟩
  have h : (neighbors a b c).mkQ (placement a b c z) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_range_self z))
  change (neighbors a b c).mkQ (mark a b c (t+1) i + mark a b c t i +
    (if i = 0 then 0 else mark a b c t (i-1))) = 0 at h
  rwa [map_add,map_add,apply_ite (neighbors a b c).mkQ,map_zero] at h

theorem push_trail (ht : t ≤ b + c) (hi : i < a + b) (hl : t ≤ c + i) :
    pushStart a b c (trail a t i) = (neighbors a b c).mkQ (mark a b c t i) := by
  induction t generalizing i with
  | zero =>
    by_cases hx : i < a
    · let j : Fin a := ⟨i,hx⟩
      change pushStart a b c (trail a 0 j.val) = _
      rw [trail_start,map_smul,push_single,double_sign]
    rw [trail_out (by omega),mark,dite_eq_right (by omega),map_zero,map_zero]
  | succ t ih =>
    by_cases hx : i < a + (t+1)
    · have h := congrArg (pushStart a b c) (trail_recurrence a t i)
      rw [map_add,map_add,apply_ite (pushStart a b c),map_zero,ih (by omega) hi (by omega)] at h
      have h' := step_relation ht hx hi hl
      by_cases hz : i = 0
      · rw [ite_eq_left hz] at h h'
        exact add_right_cancel (add_right_cancel (h.trans h'.symm))
      rw [ite_eq_right hz] at h h'
      rw [ih (by omega) (by omega) (by omega)] at h
      exact add_right_cancel (add_right_cancel (h.trans h'.symm))
    rw [trail_out (by omega),mark,dite_eq_right (by omega),map_zero,map_zero]

theorem push_column (b c : ℕ) (j : Fin a) :
    pushStart a b c (column a b c j) = 0 := by
  have h := push_trail (t := b+c) (a := a) (b := b) (c := c) (i := b+j.val)
    le_rfl (by omega) (by omega)
  rw [trail_end,map_smul,mark,dite_eq_right (by omega),map_zero] at h
  rw [← double_sign (b+j.val) (pushStart a b c (column a b c j)),h,smul_zero]

def up (a b c : ℕ) : Presented a b c →ₗ[ℤ] TriangleGroup a b c :=
  (relations a b c).liftQ (pushStart a b c) (by
    rw [relations,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact push_column b c j)

end TilingBoxes
