module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P184

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p187r1 : List Pick := [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])]

def w34p187rules : Rules := []

private def w34p187tree : Tree :=
  .split [.leaf 98313]

private theorem w34p187check : Rejected w34p187rules [w34p187r1] :=
  certify _ _ w34p187tree (by decide +kernel)

theorem w34p187 (D : Vars) (f : ℕ → ℝ) (_hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p187rules)
    (h1 : D.c * (1-D.a) + (D.a * D.e + (-1)) = 0)
    : False := by
  apply w34p187check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact finish ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) (by decide) h1

end Letac.Wide
