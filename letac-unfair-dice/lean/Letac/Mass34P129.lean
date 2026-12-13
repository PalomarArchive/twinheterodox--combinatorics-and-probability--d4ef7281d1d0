module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis25P18

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p129r1 : List Pick := (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])])
def w34p129r3 : List Pick := (choose 22 me [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p129r6 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p129r2 : List Pick := (choose 20 mc (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])])))
def w34p129r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p129r5 : List Pick := (choose 39 ma (choose 38 mt (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])])))
def w34p129r7 : List Pick := (choose 68 md (choose 67 ma (choose 65 mg (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])]))))
def w34p129r8 : List Pick := (choose 82 mdH (choose 81 maH (choose 79 mgH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])]))))

def w34p129rules : Rules := [[35, 58], [18, 77], [30, 78], [68, 98], [34, 59], [70, 159], [34, 162], [107, 164], [34, 134], [79, 136], [34, 78], [18, 40], [18, 106], [30, 134]]

private def w34p129tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.split [.leaf 2,.leaf 2,.leaf 36875675413587221375843932521028942033538202890735260753,.leaf 2197961620991763142222821821835419625795388249097,.leaf 2,.leaf 2,.leaf 4,.leaf 4],.leaf 0,.leaf 6,.leaf 0,.leaf 6,.leaf 0],.split [.leaf 8,.leaf 36779894465119066745774159437657486304725498976253644881,.leaf 8,.split [.leaf 2,.leaf 2,.leaf 464227533466993191114870829,.split [.leaf 98313,.leaf 27670117244435797055,.leaf 289480230156797140451331947394924600305348719254164970619650458633064121702461,.split [.leaf 10,.leaf 10,.leaf 405272319394113539956022868017631986456502458351321313604854302465859864632371,.leaf 347376285101114821323428774189315352018784713499072685397659936159788230089843,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 10,.leaf 10,.leaf 14,.leaf 14,.leaf 10,.leaf 10,.leaf 14,.leaf 14],.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 2,.leaf 2,.leaf 20,.leaf 20],.leaf 8,.leaf 6,.leaf 8,.leaf 6],.split [.leaf 8,.leaf 217780720123110146975387673766143255974517,.leaf 8,.leaf 24807275221521019032216820154389899676472163600355725685,.leaf 8,.leaf 6,.leaf 8,.leaf 6],.leaf 22,.leaf 22,.leaf 22,.leaf 22],.leaf 24,.leaf 24],.split [.leaf 98313,.split [.leaf 98313,.leaf 464227543050653193864285539,.split [.leaf 8,.split [.leaf 2,.leaf 2,.split [.leaf 98313,.leaf 1649267543049,.leaf 7788445758074413519465057129403401,.leaf 822752340918238068180330491904460797386991710200407996898580579,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 309485037779693239068070991,.leaf 2,.leaf 2,.leaf 20,.leaf 20],.leaf 8,.split [.leaf 2,.leaf 2,.leaf 1649267508269,.split [.leaf 98313,.leaf 27670117244435795007,.leaf 464227543050653193864288317,.leaf 1170058573077485513563024670248212316209537413642750598163521690176185686170704807317482494244393768773841075761302624279332493357,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 2,.leaf 2,.leaf 20,.leaf 20],.leaf 8,.leaf 6,.leaf 8,.leaf 6],.split [.leaf 8,.split [.leaf 2,.leaf 2,.leaf 1649267509365,.leaf 521969096282553505187488414691636279495840005510060308947173035241193492190289,.leaf 2,.leaf 2,.leaf 4,.leaf 4],.leaf 8,.split [.leaf 2,.leaf 2,.leaf 1649267509365,.split [.leaf 98313,.leaf 65567097446113016948911418640388630610677850293485104953778182325507279935828529668996601937,.leaf 131008724245303932296186066171972657748025,.leaf 152138075230437236561925929464593817717550483293947476277753350310202875222950313592104549566087669837207526149476302674095937647,.leaf 26,.leaf 26,.leaf 26,.leaf 26,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 2,.leaf 2,.leaf 4,.leaf 4],.leaf 8,.leaf 6,.leaf 8,.leaf 6],.leaf 22,.leaf 22,.leaf 22,.leaf 22],.leaf 24,.leaf 24]]]

private theorem w34p129check : Rejected w34p129rules [w34p129r1,w34p129r3,w34p129r6,w34p129r2,w34p129r4,w34p129r5,w34p129r7,w34p129r8] :=
  certify _ _ w34p129tree (by decide +kernel)

theorem w34p129 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p129rules)
    (h1 : f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1))) = 0)
    (h3 : f 22 * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h6 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h5 : f 39 * D.a + (f 38 * (1-D.c) + (f 35 * (1-D.a) + (D.d * D.e + (-1)))) = 0)
    (h7 : f 68 * D.d + (f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1))))) = 0)
    (h8 : f 82 * D.d + (f 81 * D.a + (f 79 * D.g + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    : False := by
  apply w34p129check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) (by decide) h1
  · exact finish (addChoice ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_mgH (hf 79)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h8

end Letac.Wide
