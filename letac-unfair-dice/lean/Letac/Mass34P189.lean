module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P89

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p189r3 : List Pick := [((Quad.plus mde (Quad.plus mat (Quad.opposite mI))),[])]
def w34p189r1 : List Pick := (choose 12 md (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p189r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mag (Quad.opposite mI)),[])]))
def w34p189r5 : List Pick := (choose 46 ma (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])]))
def w34p189r6 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p189r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p189r7 : List Pick := (choose 82 mdH (choose 81 maH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])])))

def w34p189rules : Rules := [[18, 35], [18, 59], [18, 162], [93, 164], [68, 84], [18, 106], [18, 92], [25, 40], [24, 41], [19, 34], [24, 84], [18, 24]]

private def w34p189tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 0,.split [.leaf 27670117244435795025,.split [.leaf 98313,.split [.leaf 2,.split [.leaf 98307,.leaf 183899467872582174168935447007811106802032234748663207963,.leaf 4,.leaf 4,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 2,.leaf 1099511731245,.leaf 2,.leaf 8,.leaf 2,.leaf 8],.leaf 10,.leaf 10],.leaf 12,.leaf 12],.leaf 0,.leaf 14],.split [.leaf 16,.leaf 18,.split [.leaf 27670117244435794971,.leaf 20,.leaf 348789431286259564550967817527394604256301,.leaf 20],.leaf 18],.leaf 22]]

private theorem w34p189check : Rejected w34p189rules [w34p189r3,w34p189r1,w34p189r2,w34p189r5,w34p189r6,w34p189r4,w34p189r7] :=
  certify _ _ w34p189tree (by decide +kernel)

theorem w34p189 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p189rules)
    (h3 : D.d * D.e + (D.a * (1-D.c) + (-1)) = 0)
    (h1 : f 12 * D.d + (f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.a * D.g + (-1))) = 0)
    (h5 : f 46 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h7 : f 82 * D.d + (f 81 * D.a + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1)))) = 0)
    : False := by
  apply w34p189check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_md (hf 12)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) D.rep_ma (hf 46)) (by decide) h5
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h7

end Letac.Wide
