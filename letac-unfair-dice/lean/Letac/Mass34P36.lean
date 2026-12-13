module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis25P14

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p36r1 : List Pick := (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])])
def w34p36r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p36r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p36r7 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p36r8 : List Pick := (choose 75 md (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))
def w34p36r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])]))))
def w34p36r5 : List Pick := (choose 39 ma (choose 38 mt (choose 37 mg (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])]))))

def w34p36rules : Rules := [[44, 106], [18, 148], [18, 150], [38, 60], [18, 40], [44, 68], [18, 46, 68], [18, 102, 106], [52, 62], [68, 98], [68, 140], [18, 60, 68], [52, 70], [52, 76], [30, 78]]

private def w34p36tree : Tree :=
  .split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 416197014858684010308535054125568095450128521945830344597048335,.leaf 1461501769700751520024150862544268274410140536073,.leaf 1099511727149,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.leaf 7808728161633426580213428320833039,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.split [.leaf 98313,.leaf 2192252545150339784018376733788237031829940572175,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 87792855857899760656634499762270148594811,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.leaf 1030047519309336473993610162371378397501733685631248619131769371,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.split [.leaf 98313,.split [.leaf 98313,.leaf 464227543627113980527449353,.leaf 1649267541001,.leaf 1099511730257,.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.split [.leaf 98313,.leaf 1649267508359,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117811371446317,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 36875675413587177139138646405615574921608368194528021801,.leaf 1099511727149,.split [.leaf 98313,.leaf 27670117811371446317,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 65599,.leaf 1099511728191,.leaf 65671],.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117811371446317,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.split [.leaf 98313,.leaf 617064234090068231824777644253365943743657134434071870129115699,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.split [.leaf 98313,.leaf 465436459430722986890595463,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.split [.leaf 98313,.leaf 27670117811371446317,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 65599,.leaf 1099511728191,.leaf 65671],.leaf 1099511727129,.leaf 27670117777011705901,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 36779895201578830924494698143729359641890674014605611055,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 36875675413587177139138646405615574921608368194528021801,.leaf 1099511727149,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 10379579878229160745865008114728059976893735942495666092677681702341675,.leaf 36875675413587177139138646405769108491403995914772253701,.leaf 309485037779692693607255157,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267511377,.leaf 1649267541001,.leaf 464227534403741943672706053,.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 5232862451454683625203854127204391,.leaf 87112291266034442679185441784593526131845,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117253025729545,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.split [.leaf 98313,.leaf 27670117253025729545,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 1099511727149,.split [.leaf 98313,.leaf 27670117253025729545,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 65599,.leaf 14,.leaf 14],.leaf 16,.leaf 16,.split [.leaf 98313,.leaf 18,.split [.leaf 98313,.leaf 20,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 18,.split [.leaf 98313,.leaf 20,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 18,.leaf 14,.leaf 18],.leaf 22,.leaf 16,.leaf 16],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 3653754225356823692668026148766447478107130631195,.leaf 1649267541001,.leaf 3908103610125012140602581604976972571448457803666655905184014057373389728642712736815,.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.split [.leaf 98313,.split [.leaf 98313,.leaf 3496697270606224584183140992870775100877185220244322132383045147,.leaf 1649267541001,.split [.leaf 98313,.leaf 24,.leaf 465436468221749459517773869,.leaf 24,.leaf 26,.leaf 24,.leaf 26,.leaf 24,.leaf 28,.leaf 28,.leaf 28,.leaf 28,.leaf 28,.leaf 28,.leaf 28,.leaf 28],.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 1099511727149,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 16,.leaf 16,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.leaf 1649267508251,.leaf 16,.leaf 16,.leaf 12,.leaf 12,.leaf 16,.leaf 16],.split [.leaf 98313,.leaf 467854319860978722162148487,.leaf 16,.leaf 16,.leaf 10,.leaf 10,.leaf 10,.leaf 10]]]

private theorem w34p36check : Rejected w34p36rules [w34p36r1,w34p36r3,w34p36r4,w34p36r7,w34p36r8,w34p36r2,w34p36r5] :=
  certify _ _ w34p36tree (by decide +kernel)

theorem w34p36 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p36rules)
    (h1 : f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (D.d * (1-D.a) + (-1)))) = 0)
    (h7 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1))))) = 0)
    (h8 : f 75 * D.d + (f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1))))) = 0)
    (h5 : f 39 * D.a + (f 38 * (1-D.c) + (f 37 * D.g + (f 35 * (1-D.a) + (D.d * D.e + (-1))))) = 0)
    : False := by
  apply w34p36check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h8
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mg (hf 37)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) (by decide) h5

end Letac.Wide
