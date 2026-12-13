module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P164

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p158r3 : List Pick := [((Quad.plus mde (Quad.plus mat (Quad.opposite mI))),[])]
def w34p158r2 : List Pick := (choose 15 me [((Quad.plus mcb (Quad.plus mag (Quad.opposite mI))),[])])
def w34p158r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p158r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p158r7 : List Pick := (choose 68 md (choose 67 ma (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])])))

def w34p158rules : Rules := [[30, 134], [30, 136], [30, 62, 106], [30, 58, 68]]

private def w34p158tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117261615665269,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 309485028700436373109312629,.leaf 1099511727185,.split [.leaf 98313,.leaf 27670117261615665269,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 65635,.leaf 1099511729269,.leaf 65671],.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117261615665269,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 464227533466993212589772917,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 27670117227255992419,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 1099511728173,.leaf 27670117227255924853,.leaf 6,.leaf 18446745211875985433,.leaf 6]]]

private theorem w34p158check : Rejected w34p158rules [w34p158r3,w34p158r2,w34p158r4,w34p158r6,w34p158r7] :=
  certify _ _ w34p158tree (by decide +kernel)

theorem w34p158 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p158rules)
    (h3 : D.d * D.e + (D.a * (1-D.c) + (-1)) = 0)
    (h2 : f 15 * D.e + (D.c * (1-D.a) + (D.a * D.g + (-1))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1))))) = 0)
    (h7 : f 68 * D.d + (f 67 * D.a + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    : False := by
  apply w34p158check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 15)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h7

end Letac.Wide
