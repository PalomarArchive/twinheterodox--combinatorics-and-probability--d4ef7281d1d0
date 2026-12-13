module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P120

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p127r3 : List Pick := [((Quad.plus mce (Quad.plus mdg (Quad.plus mat (Quad.opposite mI)))),[])]
def w34p127r1 : List Pick := (choose 12 md (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p127r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt [((Quad.plus mag (Quad.opposite mI)),[])])))
def w34p127r5 : List Pick := (choose 38 mt (choose 37 mg (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])])))
def w34p127r7 : List Pick := (choose 75 md (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))

def w34p127rules : Rules := [[18, 77], [18, 148], [18, 150], [38, 70], [38, 74], [18, 34, 38], [25, 40], [24, 41], [24, 70], [24, 74], [19, 76], [18, 24]]

private def w34p127tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 0,.leaf 0,.leaf 0,.leaf 0,.split [.leaf 98313,.leaf 1649267542025,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.split [.leaf 98313,.leaf 1649267542025,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 1099511727239,.leaf 1099511727239],.split [.leaf 0,.leaf 0,.leaf 0,.leaf 0,.split [.leaf 98313,.leaf 36779895212996813146709605770456241322185910275169947765,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 6,.leaf 8,.leaf 6],.leaf 10,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 14,.leaf 14,.leaf 14,.leaf 14,.split [.leaf 98313,.leaf 16,.leaf 18,.leaf 16,.leaf 20,.leaf 20,.leaf 20,.leaf 20],.leaf 65617,.split [.leaf 98313,.leaf 16,.leaf 18,.leaf 16,.leaf 20,.leaf 20,.leaf 20,.leaf 20],.leaf 65635],.leaf 22]]

private theorem w34p127check : Rejected w34p127rules [w34p127r3,w34p127r1,w34p127r2,w34p127r5,w34p127r7] :=
  certify _ _ w34p127tree (by decide +kernel)

theorem w34p127 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p127rules)
    (h3 : D.c * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h1 : f 12 * D.d + (f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (D.a * D.g + (-1)))) = 0)
    (h5 : f 38 * (1-D.c) + (f 37 * D.g + (f 35 * (1-D.a) + (D.d * D.e + (-1)))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    : False := by
  apply w34p127check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mce.add (D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg))).init (f := literal f)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_md (hf 12)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mg (hf 37)) D.rep_mt (hf 38)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7

end Letac.Wide
