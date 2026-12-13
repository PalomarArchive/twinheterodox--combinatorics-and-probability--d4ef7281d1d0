module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place24P9

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p182r2 : List Pick := [((Quad.plus mcb (Quad.plus mag (Quad.opposite mI))),[])]

def w34p182rules : Rules := []

private def w34p182tree : Tree :=
  .split [.leaf 98313]

private theorem w34p182check : Rejected w34p182rules [w34p182r2] :=
  certify _ _ w34p182tree (by decide +kernel)

theorem w34p182 (D : Vars) (f : ℕ → ℝ) (_hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p182rules)
    (h2 : D.c * (1-D.a) + (D.a * D.g + (-1)) = 0)
    : False := by
  apply w34p182check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact finish ((D.rep_mcb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) (by decide) h2

end Letac.Wide
