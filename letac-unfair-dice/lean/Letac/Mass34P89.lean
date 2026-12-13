module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P171

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p89r6 : List Pick := [((Quad.plus mcb (Quad.plus mdg (Quad.opposite mI))),[])]
def w34p89r3 : List Pick := (choose 26 md [((Quad.plus mat (Quad.opposite mI)),[])])
def w34p89r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p89r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p89r7 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p89r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])]))))
def w34p89r8 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))

def w34p89rules : Rules := [[52, 60], [52, 62], [68, 98], [30, 106], [34, 106], [68, 140], [18, 148], [18, 150]]

private def w34p89tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.split [.leaf 98313,.leaf 4,.leaf 174224577177512283348935273822297486692469,.leaf 4,.split [.leaf 98313,.leaf 6,.leaf 8,.leaf 6,.leaf 309485038860557183996761425,.leaf 6,.leaf 8,.leaf 6,.split [.leaf 98313,.leaf 10,.leaf 466645385394452847090832399,.leaf 10,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 6,.leaf 8,.leaf 6,.leaf 1099511731227,.leaf 6,.leaf 8,.leaf 6],.leaf 4,.leaf 1099511728155,.leaf 4],.leaf 0,.leaf 2,.leaf 0],.leaf 27670117227255924763,.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.leaf 5192297172855559823598185431010421,.leaf 0,.leaf 2,.leaf 0],.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.split [.leaf 98313,.leaf 4,.leaf 5851715714319038651335394964292307480611192737867,.leaf 4,.leaf 620278134219609986873485373646535521832555721503943870610771989,.leaf 4,.leaf 309485028700436407469052021,.leaf 4],.leaf 0,.leaf 2,.leaf 0],.leaf 1099511728245,.leaf 65581,.leaf 65653]]]

private theorem w34p89check : Rejected w34p89rules [w34p89r6,w34p89r3,w34p89r1,w34p89r4,w34p89r7,w34p89r2,w34p89r8] :=
  certify _ _ w34p89tree (by decide +kernel)

theorem w34p89 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p89rules)
    (h6 : D.c * (1-D.a) + (D.d * D.g + (-1)) = 0)
    (h3 : f 26 * D.d + (D.a * (1-D.c) + (-1)) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (D.d * (1-D.a) + (-1)))) = 0)
    (h7 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1))))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1))))) = 0)
    (h8 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    : False := by
  apply w34p89check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) (by decide) h6
  · exact finish (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h8

end Letac.Wide
