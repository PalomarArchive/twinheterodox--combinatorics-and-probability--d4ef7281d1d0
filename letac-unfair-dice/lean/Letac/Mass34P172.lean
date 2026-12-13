module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis25P24

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p172r3 : List Pick := [((Quad.plus mde (Quad.plus mat (Quad.opposite mI))),[])]
def w34p172r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mag (Quad.opposite mI)),[])]))
def w34p172r5 : List Pick := (choose 46 ma (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])]))
def w34p172r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p172r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p172r7 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))
def w34p172r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))
def w34p172r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL (choose 1 meL [((Quad.plus mabL (Quad.opposite mIL)),[])])))))

def w34p172rules : Rules := [[58, 117], [34, 122], [34, 106], [19, 34], [3, 62], [10, 84], [12, 84], [24, 41], [26, 114], [59, 116], [68, 84], [34, 92], [40, 58], [68, 98], [40, 100]]

private def w34p172tree : Tree :=
  .split [.split [.leaf 98313,.split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 0,.leaf 0,.leaf 130668434171067354116495135900008089490453,.leaf 18446745774516704373,.leaf 0,.leaf 0,.leaf 2,.leaf 2],.leaf 18446745757336834165,.leaf 1099511728191,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.split [.leaf 98313,.leaf 18446745740156962897,.leaf 18446745757336834165,.leaf 1099511728191,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 1099511729197,.leaf 1649267542025,.leaf 309485037779692693607255067,.leaf 5192297174064494506296352989875225,.leaf 65599],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 0,.leaf 0,.leaf 107004038812012663617552454277951454335763910645282513433261746240721965,.leaf 18446745774516704373,.leaf 0,.leaf 0,.leaf 2,.leaf 2],.leaf 87792855857899451171624966648165986046075,.leaf 311902879907320067231158371,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 6,.split [.leaf 8,.leaf 162962884951631545698862624717284120123550013047506700343197353234847835554080726567281204763,.leaf 8,.leaf 5192297327598073885585196969991689,.leaf 8,.leaf 309485038644384462012521517,.leaf 8,.leaf 1099511733365,.leaf 8,.leaf 10,.leaf 8,.leaf 10,.leaf 8,.leaf 10,.leaf 8,.leaf 10,.leaf 8,.leaf 12,.leaf 8,.leaf 12,.leaf 8,.leaf 12,.leaf 8,.leaf 12,.leaf 8,.leaf 10,.leaf 8,.leaf 10,.leaf 8,.leaf 10,.leaf 8,.leaf 10],.leaf 6,.leaf 309485038932614820984363125,.leaf 6,.leaf 14,.leaf 6,.leaf 14,.leaf 6,.leaf 16,.leaf 6,.leaf 16,.leaf 6,.leaf 14,.leaf 6,.leaf 14],.leaf 18,.leaf 18,.leaf 2,.leaf 2,.leaf 18,.leaf 18],.leaf 309485028988666766440894581,.leaf 311902879907320084411027573,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 1099511729197,.leaf 20,.leaf 20,.leaf 20,.leaf 20],.leaf 22,.leaf 22],.split [.split [.leaf 98313,.leaf 24,.leaf 1649267542025,.leaf 24,.split [.leaf 98313,.leaf 26,.leaf 28,.leaf 28,.leaf 1467210715214018003479796309622797573700825747483,.leaf 26,.leaf 28,.leaf 28],.leaf 24,.leaf 10384594186132892362800687841643545,.leaf 24],.split [.leaf 98313,.leaf 24,.leaf 1649267542025,.leaf 24,.leaf 20,.leaf 24,.leaf 20,.leaf 24],.leaf 309485037779693247658035245,.leaf 65671],.leaf 65617]]

private theorem w34p172check : Rejected w34p172rules [w34p172r3,w34p172r2,w34p172r5,w34p172r4,w34p172r6,w34p172r7,w34p172r1,w34p172r0] :=
  certify _ _ w34p172tree (by decide +kernel)

theorem w34p172 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p172rules)
    (h3 : D.d * D.e + (D.a * (1-D.c) + (-1)) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.a * D.g + (-1))) = 0)
    (h5 : f 46 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1))))) = 0)
    (h7 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (f 1 * D.e + (D.a * (1-D.a) + (-1)))))) = 0)
    : False := by
  apply w34p172check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) D.rep_ma (hf 46)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0

end Letac.Wide
