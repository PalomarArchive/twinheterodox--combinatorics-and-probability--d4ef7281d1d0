module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P59

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p157r2 : List Pick := (choose 15 me [((Quad.plus mcb (Quad.plus mag (Quad.opposite mI))),[])])
def w34p157r3 : List Pick := (choose 23 mg [((Quad.plus mde (Quad.plus mat (Quad.opposite mI))),[])])
def w34p157r6 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p157r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p157r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p157r5 : List Pick := (choose 46 ma (choose 45 mt (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])])))
def w34p157r7 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))
def w34p157r8 : List Pick := (choose 82 mdH (choose 81 maH (choose 78 meH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])]))))

def w34p157rules : Rules := [[21, 60], [30, 91], [18, 92], [68, 98], [20, 61], [84, 157], [20, 162], [107, 164], [20, 148], [93, 150], [20, 92], [26, 30], [30, 106], [18, 148]]

private def w34p157tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.split [.leaf 2,.leaf 2,.leaf 36875675413587221375843932521028942033538202890735260717,.leaf 5192297637083083706930274284672265,.leaf 2,.leaf 2,.leaf 4,.leaf 4],.leaf 0,.leaf 6,.leaf 0,.leaf 6,.leaf 0],.split [.leaf 8,.leaf 174140463958924667056371600053949471134558255527721481437762481966485606764589,.leaf 8,.split [.leaf 2,.leaf 2,.leaf 464227533466993191114870865,.split [.leaf 98313,.leaf 110435470874910747008636216558918821672533610630719085083,.leaf 36875676144337998186566957907767731276576713890131417131,.split [.leaf 10,.leaf 10,.leaf 309629472333711784079713380255653974819487909246905428812463481850486568007818827596191374343,.leaf 20705240076846768125962075664119509112038200072272008388430400652942451,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 10,.leaf 10,.leaf 14,.leaf 14,.leaf 10,.leaf 10,.leaf 14,.leaf 14],.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 2,.leaf 2,.leaf 20,.leaf 20],.leaf 8,.leaf 6,.leaf 8,.leaf 6],.split [.leaf 8,.leaf 36875683451846269571398437014746200009770673263931722797,.leaf 8,.leaf 416197014762905984843699662849284455646635240431352190861480291,.leaf 8,.leaf 6,.leaf 8,.leaf 6],.leaf 22,.leaf 22,.leaf 22,.leaf 22],.leaf 24,.leaf 24],.split [.leaf 98313,.split [.leaf 98313,.leaf 464227543050653193864285503,.split [.leaf 8,.split [.leaf 2,.leaf 2,.split [.leaf 98313,.leaf 1649267543049,.leaf 174592790611000430979431099487568517614382895675970694437656005595971989936137,.leaf 1461501771402163435758482803385211882982212737087,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 309485037779693239068070955,.leaf 2,.leaf 2,.leaf 20,.leaf 20],.leaf 8,.split [.leaf 2,.leaf 2,.leaf 1649267508305,.split [.leaf 98313,.leaf 27670117244435795043,.leaf 12980742621444935203081543676401739,.leaf 3541226805795492011268243525150254021017575531366253819017345838696011669461089352219635936430187564035604810340431,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 2,.leaf 2,.leaf 20,.leaf 20],.leaf 8,.leaf 6,.leaf 8,.leaf 6],.split [.leaf 8,.split [.leaf 2,.leaf 2,.leaf 1649267509365,.leaf 2203670611762581789449891781570255162811346916391,.leaf 2,.leaf 2,.leaf 4,.leaf 4],.leaf 8,.split [.leaf 2,.leaf 2,.leaf 1649267509365,.split [.leaf 98313,.leaf 289932546456253372939967291679391550680372129172975541146618176070531212777517,.leaf 465436468221749493877512267,.leaf 6907808480909898751188701829559822494779621252628746063499847373034158536516767325588779514084195199424798650099707397758271918127159411,.leaf 26,.leaf 26,.leaf 26,.leaf 26,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 2,.leaf 2,.leaf 4,.leaf 4],.leaf 8,.leaf 6,.leaf 8,.leaf 6],.leaf 22,.leaf 22,.leaf 22,.leaf 22],.leaf 24,.leaf 24]]]

private theorem w34p157check : Rejected w34p157rules [w34p157r2,w34p157r3,w34p157r6,w34p157r1,w34p157r4,w34p157r5,w34p157r7,w34p157r8] :=
  certify _ _ w34p157tree (by decide +kernel)

theorem w34p157 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p157rules)
    (h2 : f 15 * D.e + (D.c * (1-D.a) + (D.a * D.g + (-1))) = 0)
    (h3 : f 23 * D.g + (D.d * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h6 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (D.d * (1-D.a) + (-1)))) = 0)
    (h5 : f 46 * D.a + (f 45 * (1-D.c) + (f 42 * (1-D.a) + (D.d * D.g + (-1)))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    (h8 : f 82 * D.d + (f 81 * D.a + (f 78 * D.e + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    : False := by
  apply w34p157check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 15)) (by decide) h2
  · exact finish (addChoice ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 23)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_meH (hf 78)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h8

end Letac.Wide
