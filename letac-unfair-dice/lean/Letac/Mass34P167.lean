module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis25P37

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p167r3 : List Pick := [((Quad.plus mdb (Quad.plus mat (Quad.opposite mI))),[])]

def w34p167rules : Rules := []

private def w34p167tree : Tree :=
  .split [.leaf 98313]

private theorem w34p167check : Rejected w34p167rules [w34p167r3] :=
  certify _ _ w34p167tree (by decide +kernel)

theorem w34p167 (D : Vars) (f : ℕ → ℝ) (_hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p167rules)
    (h3 : D.d * (1-D.a) + (D.a * (1-D.c) + (-1)) = 0)
    : False := by
  apply w34p167check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact finish ((D.rep_mdb.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3

end Letac.Wide
