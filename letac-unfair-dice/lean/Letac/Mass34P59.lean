module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P40

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p59r2 : List Pick := (choose 19 md (choose 15 me [((Quad.plus mcb (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p59r7 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p59r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p59r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p59r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p59r6 : List Pick := (choose 46 ma (choose 45 mt (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])])))
def w34p59r8 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))

def w34p59rules : Rules := [[21, 60], [18, 92], [44, 68], [52, 62], [68, 98], [20, 61], [20, 148], [20, 150], [44, 92], [46, 92], [52, 84], [52, 90], [20, 46, 52], [26, 30], [30, 106], [38, 98], [44, 106], [18, 38, 46], [20, 38], [38, 46, 52]]

private def w34p59tree : Tree :=
  .split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.split [.leaf 98313,.leaf 464227533466993736575685657,.leaf 24483929847711906627187356439619339134590870061864384395008010980572237080263101466167407890372888064051232532980367420617073587634826863973391,.leaf 1099511727203,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 0,.leaf 4,.leaf 0,.leaf 4,.leaf 0],.leaf 465436458998377972418809097,.leaf 1099511727149,.split [.leaf 98313,.leaf 0,.leaf 6,.leaf 0,.leaf 8,.leaf 0,.leaf 6,.leaf 0],.split [.leaf 98313,.leaf 0,.leaf 6,.leaf 0,.leaf 4,.leaf 0,.leaf 4,.leaf 0],.leaf 465436458998377972418809115,.leaf 10404876745643354672639518110223239],.split [.leaf 98313,.split [.leaf 10,.leaf 620278146383794107501545689701691760159141169195314322327474219,.leaf 10,.split [.leaf 98313,.leaf 46116861300965477457,.leaf 1649267508305,.split [.leaf 98313,.leaf 27670117244435796067,.leaf 2262568803575457629602739640027499827839686142747071437781276765,.leaf 6901746979924178511654884431584800040319333594387132413021956784429153,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 10,.leaf 4,.leaf 10,.leaf 4],.split [.leaf 10,.split [.leaf 98313,.leaf 24807273765728155371982453619192497427726351913860534577,.split [.leaf 98313,.leaf 1649267544073,.leaf 27670117811371448329,.leaf 5212579582459220645336609858884873,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 309485037779693256247940139,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 10,.leaf 1099511727129,.leaf 10,.leaf 8,.leaf 10,.leaf 8],.leaf 5212579577623517150705259506666577,.split [.leaf 10,.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 20,.split [.leaf 98313,.leaf 1649267544073,.leaf 12627348093018295161562876485898296396223102097429596008274931460372333495289488152585,.leaf 616858819004872064976158515629395900092006061219009653896657048788414161764535113920310128500884098255673601988695,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 20,.leaf 22,.leaf 20],.leaf 10,.leaf 6,.leaf 10,.leaf 8,.leaf 10,.leaf 6],.split [.leaf 10,.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 20,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 10,.leaf 6,.leaf 10,.leaf 4,.leaf 10,.leaf 4],.leaf 24,.leaf 24],.split [.leaf 98313,.split [.leaf 10,.leaf 464227542690365223674646645,.leaf 10,.leaf 416196990242975150154871104563149786607631081775103702674248273,.leaf 10,.leaf 4,.leaf 10,.leaf 4],.leaf 1649267508269,.leaf 310693954087705438056451077,.split [.leaf 10,.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 20,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 10,.leaf 6,.leaf 10,.leaf 8,.leaf 10,.leaf 6],.split [.leaf 10,.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 20,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 10,.leaf 6,.leaf 10,.leaf 4,.leaf 10,.leaf 4],.leaf 24,.leaf 24],.leaf 26,.leaf 26,.leaf 26,.leaf 26],.leaf 28,.leaf 28],.split [.leaf 98313,.leaf 30,.split [.leaf 98313,.split [.leaf 98313,.leaf 32,.leaf 34,.leaf 32,.split [.leaf 98313,.leaf 0,.leaf 6,.leaf 0,.leaf 7808728471118482518418681319526409,.leaf 0,.leaf 6,.leaf 0],.leaf 32,.leaf 34,.leaf 32],.leaf 36,.leaf 36,.split [.leaf 98313,.leaf 32,.split [.leaf 98313,.leaf 0,.leaf 1649267542025,.leaf 0,.leaf 465436468221751108785213449,.leaf 0,.leaf 65561,.leaf 0],.leaf 32,.leaf 217780727891272721733596722861082729844227,.leaf 32,.leaf 38,.leaf 32],.split [.leaf 98313,.leaf 32,.leaf 34,.leaf 32,.split [.leaf 98313,.leaf 0,.leaf 6,.leaf 0,.leaf 27670117777011707985,.leaf 0,.leaf 6,.leaf 0],.leaf 32,.leaf 34,.leaf 32],.leaf 36,.leaf 36],.leaf 30],.split [.leaf 1649267508359,.leaf 30,.leaf 28,.leaf 28]]

private theorem w34p59check : Rejected w34p59rules [w34p59r2,w34p59r7,w34p59r1,w34p59r3,w34p59r4,w34p59r6,w34p59r8] :=
  certify _ _ w34p59tree (by decide +kernel)

theorem w34p59 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p59rules)
    (h2 : f 19 * D.d + (f 15 * D.e + (D.c * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h7 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (D.d * (1-D.a) + (-1)))) = 0)
    (h6 : f 46 * D.a + (f 45 * (1-D.c) + (f 42 * (1-D.a) + (D.d * D.g + (-1)))) = 0)
    (h8 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    : False := by
  apply w34p59check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 15)) D.rep_md (hf 19)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h8

end Letac.Wide
