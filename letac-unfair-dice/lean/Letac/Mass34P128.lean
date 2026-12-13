module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P176

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p128r3 : List Pick := [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])]
def w34p128r1 : List Pick := (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])])
def w34p128r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p128r6 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p128r7 : List Pick := (choose 75 md (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))

def w34p128rules : Rules := [[18, 148], [18, 150], [18, 62, 106], [18, 60, 68]]

private def w34p128tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117261615665269,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 309485028700436373109312629,.leaf 1099511727149,.split [.leaf 98313,.leaf 27670117261615665269,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 65599,.leaf 1099511729269,.leaf 65671],.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117261615665269,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 2203670568546721109361213578221854875326385262709,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 27670117227255992383,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 1099511728209,.leaf 27670117227255924853,.leaf 6,.leaf 18446745211875985433,.leaf 6]]]

private theorem w34p128check : Rejected w34p128rules [w34p128r3,w34p128r1,w34p128r4,w34p128r6,w34p128r7] :=
  certify _ _ w34p128tree (by decide +kernel)

theorem w34p128 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p128rules)
    (h3 : D.d * D.g + (D.a * (1-D.c) + (-1)) = 0)
    (h1 : f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (D.d * (1-D.a) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1))))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    : False := by
  apply w34p128check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7

end Letac.Wide
