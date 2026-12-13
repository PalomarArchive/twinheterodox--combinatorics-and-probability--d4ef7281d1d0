module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P152

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p166r3 : List Pick := (choose 23 mg [((Quad.plus mdb (Quad.plus mat (Quad.opposite mI))),[])])
def w34p166r4 : List Pick := (choose 37 mg [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])])
def w34p166r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p166r5 : List Pick := (choose 48 mc (choose 46 ma (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])])))
def w34p166r6 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p166r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])]))))
def w34p166r7 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))

def w34p166rules : Rules := [[18, 92], [18, 96], [46, 92], [46, 96], [38, 46], [40, 102], [20, 106], [26, 84], [84, 143], [20, 148], [20, 150], [40, 74], [18, 148], [18, 150], [18, 26, 74]]

private def w34p166tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 1108101663771,.leaf 87792855857899452380568800662378384527643,.leaf 1099511729251,.leaf 49135639769059284735708125708731949302481519755684548635,.leaf 65599,.leaf 18446745757336833051,.leaf 65671],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 464227542690365773430459473,.leaf 4,.leaf 4,.leaf 6,.leaf 6,.leaf 4,.leaf 4],.split [.leaf 98313,.split [.leaf 98313,.leaf 1099511729173,.split [.leaf 98313,.leaf 174140463958923845910993724911362034214155705483633645417530107115315113595985,.leaf 740454435733954047339133852712519900500013,.leaf 310693954375935848567902309,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 1099511729251,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 14,.leaf 4,.leaf 14,.leaf 6,.leaf 14,.leaf 4,.leaf 14],.split [.leaf 98313,.leaf 14,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 1099511727407,.leaf 65653],.split [.leaf 98313,.split [.leaf 98313,.leaf 1854406588990414076028587415131545947785893435863256608639618075,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.leaf 87112293801335649180264479767654670864923,.split [.leaf 98313,.split [.leaf 16,.leaf 16,.leaf 49143497785741826353838621310620526220937484085537186823621837857127347608336440503189018639,.leaf 24711494980967589656159193222205748139630080027114215541,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 16,.leaf 16,.leaf 20,.leaf 20,.leaf 16,.leaf 16,.leaf 18,.leaf 18],.leaf 2203670568206436288268404796822069008894573745185,.leaf 1099511729269,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 1099511727221,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 4,.leaf 4,.leaf 6,.leaf 6,.leaf 4,.leaf 4],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 12980742620236009671697247703766025,.leaf 27670117794191576181,.leaf 131349001521339897038094588451832381640211,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.split [.leaf 98313,.leaf 24711492794424209501215274508312224241316896179853825105,.leaf 27670117794191576181,.split [.leaf 16,.leaf 16,.leaf 1028440386350801644842161520729334425994704685263492838093658193,.leaf 87112293801335654015976765424889239769205,.leaf 16,.leaf 16,.leaf 24,.leaf 24,.leaf 16,.leaf 16,.leaf 26,.leaf 26,.leaf 16,.leaf 16,.leaf 24,.leaf 24],.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 1099511727221,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 14,.leaf 4,.leaf 14,.leaf 6,.leaf 14,.leaf 4,.leaf 14],.leaf 28,.leaf 65581,.leaf 28]]]

private theorem w34p166check : Rejected w34p166rules [w34p166r3,w34p166r4,w34p166r1,w34p166r5,w34p166r6,w34p166r2,w34p166r7] :=
  certify _ _ w34p166tree (by decide +kernel)

theorem w34p166 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p166rules)
    (h3 : f 23 * D.g + (D.d * (1-D.a) + (D.a * (1-D.c) + (-1))) = 0)
    (h4 : f 37 * D.g + (D.c * (1-D.a) + (D.d * D.e + (-1))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1)))) = 0)
    (h5 : f 48 * D.c + (f 46 * D.a + (f 42 * (1-D.a) + (D.d * D.g + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1))))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1))))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    : False := by
  apply w34p166check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mdb.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 23)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 37)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_ma (hf 46)) D.rep_mc (hf 48)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7

end Letac.Wide
