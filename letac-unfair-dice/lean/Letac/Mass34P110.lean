module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place24P11

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p110r3 : List Pick := [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])]
def w34p110r5 : List Pick := [((Quad.plus mcb (Quad.plus mdt (Quad.opposite mI))),[])]

def w34p110rules : Rules := []

private def w34p110tree : Tree :=
  .split [.split [.leaf 98313]]

private theorem w34p110check : Rejected w34p110rules [w34p110r3,w34p110r5] :=
  certify _ _ w34p110tree (by decide +kernel)

theorem w34p110 (D : Vars) (f : ℕ → ℝ) (_hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p110rules)
    (h3 : D.d * D.g + (D.a * (1-D.c) + (-1)) = 0)
    (h5 : D.c * (1-D.a) + (D.d * (1-D.c) + (-1)) = 0)
    : False := by
  apply w34p110check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact finish ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish ((D.rep_mcb.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) (by decide) h5

end Letac.Wide
