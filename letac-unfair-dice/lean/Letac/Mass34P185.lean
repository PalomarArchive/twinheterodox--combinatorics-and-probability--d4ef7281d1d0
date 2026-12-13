module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P106

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p185r3 : List Pick := [((Quad.plus mce (Quad.plus mdg (Quad.plus mat (Quad.opposite mI)))),[])]
def w34p185r1 : List Pick := (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])])
def w34p185r2 : List Pick := (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])])
def w34p185r5 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p185r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p185r6 : List Pick := (choose 82 mdH (choose 81 maH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])])))

def w34p185rules : Rules := [[18, 35], [18, 59], [18, 162], [107, 164], [68, 98], [18, 106]]

private def w34p185tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 0,.split [.leaf 98313,.split [.leaf 2,.split [.leaf 98307,.leaf 5115255907604996509134226915064302081880279323735,.leaf 4,.leaf 4,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 2,.split [.leaf 98307,.leaf 33749930206699991327545796080211007,.leaf 4,.leaf 4,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 2,.leaf 8,.leaf 2,.leaf 8],.leaf 10,.leaf 10]]]]

private theorem w34p185check : Rejected w34p185rules [w34p185r3,w34p185r1,w34p185r2,w34p185r5,w34p185r4,w34p185r6] :=
  certify _ _ w34p185tree (by decide +kernel)

theorem w34p185 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p185rules)
    (h3 : D.c * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h1 : f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1))) = 0)
    (h2 : f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1))) = 0)
    (h5 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h6 : f 82 * D.d + (f 81 * D.a + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1)))) = 0)
    : False := by
  apply w34p185check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mce.add (D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg))).init (f := literal f)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) (by decide) h1
  · exact finish (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h6

end Letac.Wide
