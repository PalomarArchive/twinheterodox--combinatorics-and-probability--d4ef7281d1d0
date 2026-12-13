module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place24P7

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p130r1 : List Pick := (choose 12 md [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])])
def w34p130r3 : List Pick := (choose 26 md [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p130r6 : List Pick := (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])])

def w34p130rules : Rules := [[24, 84]]

private def w34p130tree : Tree :=
  .split [.leaf 98313,.split [.leaf 98313,.split [.leaf 465436468221749489582540827,.leaf 0]]]

private theorem w34p130check : Rejected w34p130rules [w34p130r1,w34p130r3,w34p130r6] :=
  certify _ _ w34p130tree (by decide +kernel)

theorem w34p130 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p130rules)
    (h1 : f 12 * D.d + (D.c * (1-D.a) + (D.a * D.e + (-1))) = 0)
    (h3 : f 26 * D.d + (D.c * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h6 : f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1))) = 0)
    : False := by
  apply w34p130check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 12)) (by decide) h1
  · exact finish (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) (by decide) h6

end Letac.Wide
