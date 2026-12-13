module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P188

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p180r3 : List Pick := [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])]

def w34p180rules : Rules := []

private def w34p180tree : Tree :=
  .split [.leaf 98313]

private theorem w34p180check : Rejected w34p180rules [w34p180r3] :=
  certify _ _ w34p180tree (by decide +kernel)

theorem w34p180 (D : Vars) (f : ℕ → ℝ) (_hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p180rules)
    (h3 : D.c * D.e + (D.a * (1-D.c) + (-1)) = 0)
    : False := by
  apply w34p180check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact finish ((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3

end Letac.Wide
