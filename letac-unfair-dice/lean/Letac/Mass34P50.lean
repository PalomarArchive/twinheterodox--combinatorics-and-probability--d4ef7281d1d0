module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P170

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p50r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p50r3 : List Pick := (choose 26 md (choose 22 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])]))
def w34p50r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p50r7 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))
def w34p50r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 1 meL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))
def w34p50r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])]))))

def w34p50rules : Rules := [[44, 52], [10, 44], [12, 44], [3, 60], [44, 58, 68], [44, 116, 122], [24, 44], [26, 44], [34, 52], [40, 44], [40, 114], [40, 116], [2, 52], [24, 58], [52, 62], [20, 24, 52], [26, 114], [6, 10, 52]]

private def w34p50tree : Tree :=
  .split [.split [.leaf 98313,.leaf 1099511727149,.leaf 1099511727131,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117777011705937,.leaf 36971465890360972170642606294657797172681342403310128191,.split [.leaf 98311,.leaf 27670117798486543443,.leaf 87792858454047729323311040853798455184655,.leaf 1099511728173,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 27670117777011707145,.split [.leaf 98311,.leaf 27670117798486543443,.split [.leaf 98313,.leaf 27742175353869764637,.leaf 6,.leaf 6,.leaf 36779895207287821695321113533827424767986682211445315133,.leaf 1099511729213,.leaf 6,.leaf 6,.leaf 1649267543049,.leaf 8,.leaf 6,.leaf 6,.leaf 65561,.leaf 8,.leaf 6,.leaf 6],.leaf 1099511728173,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 10,.leaf 10],.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 12,.leaf 12],.leaf 16,.leaf 16],.split [.leaf 98313,.leaf 18,.split [.leaf 98313,.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 20,.leaf 27670117777011705937,.leaf 20,.leaf 22,.leaf 20],.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 20,.split [.leaf 98311,.leaf 24,.leaf 27670117777011706963,.leaf 24,.leaf 464227533539051352088448079,.leaf 24,.leaf 309485037851750833105998089,.leaf 24,.split [.leaf 98313,.leaf 26,.leaf 6,.leaf 6,.leaf 28,.leaf 26,.leaf 6,.leaf 6,.leaf 131689281231265173796420541761807911585793,.leaf 26,.leaf 6,.leaf 6,.leaf 28,.leaf 26,.leaf 6,.leaf 6],.leaf 24,.leaf 1099511727369,.leaf 24,.leaf 1099511727113,.leaf 24,.leaf 65563,.leaf 24],.leaf 20,.leaf 22,.leaf 20],.leaf 30,.split [.leaf 98313,.leaf 32,.leaf 22,.leaf 32,.split [.leaf 98311,.leaf 24,.leaf 773712570958456015376420945,.leaf 24,.leaf 464227533539051352088448079,.leaf 24,.leaf 34,.leaf 24,.split [.leaf 98313,.leaf 10379581318045734030111626684040217202448354281890361778840592468612177,.leaf 6,.leaf 6,.leaf 28,.leaf 28,.leaf 6,.leaf 6,.leaf 131689281231265173796420541761807911585793,.leaf 18446745757336833069,.leaf 6,.leaf 6,.leaf 28,.leaf 28,.leaf 6,.leaf 6],.leaf 24,.leaf 1099511727369,.leaf 24,.leaf 1099511727113,.leaf 24,.leaf 34,.leaf 24],.leaf 32,.leaf 22,.leaf 32],.leaf 65581,.split [.leaf 98313,.leaf 32,.leaf 22,.leaf 32,.leaf 1649267508269,.leaf 32,.leaf 22,.leaf 32],.leaf 30],.leaf 18],.leaf 65671]

private theorem w34p50check : Rejected w34p50rules [w34p50r2,w34p50r3,w34p50r1,w34p50r7,w34p50r0,w34p50r4] :=
  certify _ _ w34p50tree (by decide +kernel)

theorem w34p50 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p50rules)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (D.a * D.e + (-1)))) = 0)
    (h7 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 1 * D.e + (D.a * (1-D.a) + (-1))))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (f 29 * D.e + (D.d * (1-D.a) + (-1))))) = 0)
    : False := by
  apply w34p50check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4

end Letac.Wide
