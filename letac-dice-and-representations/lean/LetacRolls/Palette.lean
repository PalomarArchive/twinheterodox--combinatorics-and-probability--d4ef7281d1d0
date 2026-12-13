module

public import LetacRolls.Initial
public import LetacRolls.Fair

@[expose] public section
namespace Letac.Rolls
open Expr

theorem special_unrestricted : excluded specialP specialC specialD := by
  intro A B a s t h
  let b : Grading := ⟨3,2,0⟩
  have hl : Listed A B a specialC (unrestricted b specialC specialD specialP) :=
    t.arbitrary s h (by unfold b;decide +kernel)
  have sub : (unrestricted b specialC specialD specialP).all
      (fun r ↦ Exceptional.rows.contains r) = true := by unfold b;decide +kernel
  exact special_impossible s t (fun h' ↦ List.contains_iff_mem.mp (List.all_eq_true.mp sub _ (hl h')))

abbrev Triple := ℤ × ℤ × ℤ
abbrev Palette := Triple × Triple × Triple

def cubic (m : Triple) : Expr := ⟨m.1,m.2.1,m.2.2,1,0⟩
def quadratic (v : Triple) : Expr := ⟨v.1,v.2.1,v.2.2,0,0⟩

def blocked (x : Palette) :=
  excluded (cubic x.1) (quadratic x.2.1) (quadratic x.2.2)

def batch : List Palette → Prop
  | [] => True
  | x::xs => blocked x ∧ batch xs

theorem batch_ok {xs : List Palette} (h : batch xs) : ∀ x ∈ xs, blocked x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl|he
    · exact h.1
    exact ih h.2 _ he

end Letac.Rolls
