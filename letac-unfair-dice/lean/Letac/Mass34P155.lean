module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place24P4

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p155r3 : List Pick := (choose 22 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p155r5 : List Pick := (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])])
def w34p155r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p155r7 : List Pick := (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])]))
def w34p155r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt [((Quad.plus mae (Quad.opposite mI)),[])])))

def w34p155rules : Rules := [[24, 41], [26, 44], [40, 44]]

private def w34p155tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 1649267509293,.split [.leaf 98313,.split [.leaf 98313,.leaf 464227542690365790610329681,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 466645384817992618773384785,.leaf 1099511728245],.leaf 4,.leaf 4],.split [.leaf 1649267509293,.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117777011707985,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 2203670568546721109361061253568367258142976839999,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 311902879907320084411026513],.leaf 4,.leaf 4]]]

private theorem w34p155check : Rejected w34p155rules [w34p155r3,w34p155r5,w34p155r2,w34p155r7,w34p155r1] :=
  certify _ _ w34p155tree (by decide +kernel)

theorem w34p155 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p155rules)
    (h3 : f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h5 : f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1)))) = 0)
    (h7 : f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (D.a * D.e + (-1)))) = 0)
    : False := by
  apply w34p155check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) (by decide) h5
  · exact finish (addChoice (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1

end Letac.Wide
