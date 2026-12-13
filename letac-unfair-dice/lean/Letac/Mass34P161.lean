module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P88

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p161r2 : List Pick := (choose 19 md [((Quad.plus mce (Quad.plus mag (Quad.opposite mI))),[])])
def w34p161r3 : List Pick := (choose 22 me [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p161r5 : List Pick := (choose 37 mg [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])])
def w34p161r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p161r7 : List Pick := (choose 75 md (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))
def w34p161r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])]))))

def w34p161rules : Rules := [[58, 148], [62, 148], [68, 140], [74, 148], [74, 150], [24, 26, 74], [24, 44], [26, 44], [38, 74], [38, 44]]

private def w34p161tree : Tree :=
  .split [.split [.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267541001,.split [.leaf 98313,.leaf 0,.leaf 116244408987646433701456736333568368635268050817081304538686532666176561058897,.leaf 0,.leaf 2,.leaf 0,.leaf 2,.leaf 0,.leaf 1649267542025,.leaf 0,.leaf 1099511731299,.leaf 0,.leaf 2,.leaf 0,.leaf 2,.leaf 0],.leaf 1099511730185,.leaf 5192297332433768300959629823807515,.leaf 18446745757336834075,.leaf 309485037779693239068168219,.leaf 65635],.leaf 5192297175273420325911510445558811,.leaf 18446745757336833051,.split [.leaf 98313,.split [.leaf 98313,.leaf 6955666651501029491942297198676907161092309169488638655459147219310125,.leaf 18590860928232820763,.leaf 309485038356154025731265653,.leaf 1649267545097,.leaf 18446745774516703277,.leaf 18446745740157030427,.leaf 1237940067315787181741740149,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 310693954520051062413562123,.leaf 1099511730185,.leaf 5192297332433768300959629823807515,.leaf 18446745757336834075,.leaf 309485038067923632399749147,.leaf 65635],.leaf 1099511729161,.leaf 18446745740157029403,.leaf 65599],.split [.leaf 98313,.split [.leaf 98313,.leaf 479117580494256911414734450291159936962623,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 6,.leaf 6],.split [.leaf 98313,.leaf 773712543576570298143707199,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 6,.leaf 6],.leaf 18446745757336833051,.split [.leaf 98313,.leaf 773712543576570298143707199,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 6,.leaf 6],.leaf 1099511729161,.leaf 10,.leaf 10]],.split [.split [.leaf 98313,.leaf 773712570958454370403978249,.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 12,.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267541001,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 6,.leaf 6],.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 12,.leaf 12]]],.split [.split [.leaf 27670117777011705883,.leaf 16],.leaf 18]]

private theorem w34p161check : Rejected w34p161rules [w34p161r2,w34p161r3,w34p161r5,w34p161r1,w34p161r7,w34p161r4] :=
  certify _ _ w34p161tree (by decide +kernel)

theorem w34p161 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p161rules)
    (h2 : f 19 * D.d + (D.c * D.e + (D.a * D.g + (-1))) = 0)
    (h3 : f 22 * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h5 : f 37 * D.g + (D.c * (1-D.a) + (D.d * D.e + (-1))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (D.a * D.e + (-1)))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (f 29 * D.e + (D.d * (1-D.a) + (-1))))) = 0)
    : False := by
  apply w34p161check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 19)) (by decide) h2
  · exact finish (addChoice ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 37)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4

end Letac.Wide
