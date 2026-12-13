module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P71

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p60r2 : List Pick := (choose 15 me [((Quad.plus mcb (Quad.plus mag (Quad.opposite mI))),[])])
def w34p60r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p60r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p60r7 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p60r8 : List Pick := (choose 68 md (choose 67 ma (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])])))
def w34p60r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))
def w34p60r5 : List Pick := (choose 41 mc (choose 39 ma (choose 38 mt (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])]))))
def w34p60r6 : List Pick := (choose 46 ma (choose 45 mt (choose 43 me (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])]))))

def w34p60rules : Rules := [[30, 134], [30, 136], [30, 44, 68], [46, 106], [24, 58], [26, 30], [46, 68], [30, 100, 106], [52, 62], [68, 98], [68, 126], [30, 58, 68], [52, 84], [52, 90], [18, 92], [52, 76], [30, 78], [30, 82]]

private def w34p60tree : Tree :=
  .split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117811371446353,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 36875675413587177139138646405615574921608368194528021837,.leaf 1099511727185,.split [.leaf 98313,.leaf 27670117811371446353,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 65635,.leaf 1099511728227,.leaf 65671],.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117811371446353,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 3653754182481242702222060357597435409674472067159,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 465436459430722986890595463,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 27670117811371446353,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 65635,.leaf 1099511728227,.leaf 65671],.leaf 1099511727129,.leaf 27670117777011705937,.leaf 4,.leaf 4,.leaf 4],.split [.leaf 98313,.split [.leaf 98313,.leaf 131008716456858636031473253561585742449679,.leaf 1461501769700751520024150862544268274410140536073,.leaf 1099511727185,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.split [.leaf 98313,.split [.leaf 98313,.leaf 18173039628677647867583954975593047,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 2192252545150339784018376733788237031829940572175,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 87792855857899760656634499762270148594811,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.split [.leaf 98313,.split [.leaf 98313,.leaf 18173039628677638644213026222314041,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.leaf 464227543627113980527449353,.leaf 1649267510333,.leaf 1099511730221,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 1649267508359,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 36779895201578830924494698143729359641890674014605611091,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 36875675413587177139138646405615574921608368194528021837,.leaf 1099511727185,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.split [.leaf 98313,.leaf 10379579878229160745865008114728059976893735942495666092677681702341711,.leaf 36875675413587177139138646405769108491403995914772253701,.leaf 309485037779692693607255157,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267511341,.leaf 1649267541001,.leaf 464227534403741943672706053,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 5232862451454683625203854127204427,.leaf 87112291266034442679185441784593526131845,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117253025729545,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 27670117253025729545,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 1099511727185,.split [.leaf 98313,.leaf 27670117253025729545,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 65635,.leaf 14,.leaf 14],.leaf 16,.leaf 16,.split [.leaf 98313,.leaf 18,.split [.leaf 98313,.leaf 20,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 18,.split [.leaf 98313,.leaf 20,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 18,.leaf 14,.leaf 18],.leaf 22,.leaf 16,.leaf 16],.split [.leaf 98313,.leaf 1649267508251,.leaf 16,.leaf 16,.leaf 4,.leaf 4,.leaf 16,.leaf 16],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 3653754225356823692668026148766447478107130631195,.leaf 1649267541001,.leaf 553220723912272465187040882390033488083282244459114808193539183673833630812910076911488886315750501,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.leaf 618671232859465226872697796850158755737959882036399435904324635,.leaf 1649267541001,.split [.leaf 98313,.split [.leaf 98313,.leaf 24,.leaf 131008719053006915392085651785143090748499,.leaf 24,.leaf 26,.leaf 24,.leaf 26,.leaf 24,.leaf 28,.leaf 28,.leaf 28,.leaf 28,.leaf 28,.leaf 28,.leaf 28,.leaf 28],.leaf 30,.leaf 30,.leaf 32,.leaf 32,.leaf 32,.leaf 32,.leaf 34,.leaf 34,.leaf 34,.leaf 34,.leaf 32,.leaf 32,.leaf 32,.leaf 32],.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 1099511727185,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 16,.leaf 16,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.leaf 467854319860978722162148487,.leaf 16,.leaf 16,.leaf 12,.leaf 12,.leaf 12,.leaf 12]]]

private theorem w34p60check : Rejected w34p60rules [w34p60r2,w34p60r3,w34p60r4,w34p60r7,w34p60r8,w34p60r1,w34p60r5,w34p60r6] :=
  certify _ _ w34p60tree (by decide +kernel)

theorem w34p60 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p60rules)
    (h2 : f 15 * D.e + (D.c * (1-D.a) + (D.a * D.g + (-1))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h7 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1))))) = 0)
    (h8 : f 68 * D.d + (f 67 * D.a + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    (h5 : f 41 * D.c + (f 39 * D.a + (f 38 * (1-D.c) + (f 35 * (1-D.a) + (D.d * D.e + (-1))))) = 0)
    (h6 : f 46 * D.a + (f 45 * (1-D.c) + (f 43 * D.e + (f 42 * (1-D.a) + (D.d * D.g + (-1))))) = 0)
    : False := by
  apply w34p60check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 15)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h8
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) D.rep_mc (hf 41)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_me (hf 43)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) (by decide) h6

end Letac.Wide
