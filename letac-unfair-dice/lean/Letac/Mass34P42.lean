module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis25P16

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p42r4 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])]
def w34p42r2 : List Pick := (choose 20 mc (choose 17 mt (choose 15 me [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])])))
def w34p42r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p42r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p42r8 : List Pick := (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))
def w34p42r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))
def w34p42r7 : List Pick := (choose 68 md (choose 67 ma (choose 65 mg (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])]))))

def w34p42rules : Rules := [[46, 148], [30, 100, 106], [30, 44, 52], [52, 140], [52, 142], [24, 140], [26, 98], [44, 134], [24, 142], [34, 106], [24, 100], [26, 140], [34, 52], [40, 44, 98], [40, 140]]

private def w34p42tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.leaf 310693963311076925155412067,.split [.leaf 98313,.split [.leaf 98313,.leaf 1472919749881267054110787151963435171781011607597,.leaf 5192297332433768300960750810271789,.leaf 5192297637083083706929698759217197,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 2203670524990578143480935512414217824108007296045,.leaf 1099511729197,.leaf 2203670524990578143480935512414217823008495799341,.leaf 309485037779692715082091547,.leaf 2203670569907850658174302406292088356328706247725,.leaf 65599],.split [.leaf 98313,.split [.leaf 98313,.leaf 9281504127565257054759623211427665310079015865273805806392624136499424635296268349912612587285222516756599,.leaf 27670117781306673235,.leaf 1099511730293,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 88133140820968821320343850801534328736885,.leaf 1099511729197,.leaf 27670117227255925877,.leaf 65557,.leaf 2,.leaf 2],.leaf 310693963311076925155412085,.leaf 4,.split [.leaf 98313,.split [.leaf 98313,.leaf 6,.leaf 8,.leaf 6,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 130668434191349754048739672946109510159459,.leaf 1099511729197,.leaf 27670117227255925859,.leaf 65557,.leaf 2,.leaf 2],.leaf 4],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 65567102295196233532307705667386528164831784798330357175403142232148563012086497251428570115,.leaf 130668436787498179689376604828256813814867,.leaf 10433499774777337635066741133565818861502355532567424825104745097172233,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.leaf 2192252544469777727454419999932423137167809811495,.leaf 27670117261615666221,.split [.leaf 98313,.leaf 1640438142128878221740970897379291288246738391437014279501868240647332207562768347971609804633381707,.leaf 637761154462011345741555241506070382333851481158111695409168546458362573887497,.leaf 2923003363135239571150130601664194279803673745489,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 1234128442989739589127761687954606767996171232552301615428900963,.leaf 18446745830351345691,.leaf 309485038067923688234260579,.leaf 1099511732323,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 1099511730293,.leaf 1649267541001,.leaf 65617,.leaf 18446745757336834385,.leaf 65653],.leaf 311902889563037161507359747,.leaf 1099511729197,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.split [.leaf 98313,.split [.leaf 98313,.leaf 414590040513436193566298155481863759301967554063969268378210331,.leaf 5192297332433768300959651298644013,.leaf 5192297327598073885584634329337901,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 131689281231265337001397542825496305307673,.leaf 1234128479865413484123214459146925152204380592623185684995477549,.leaf 262017430337851242727841505281243762954285,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 1099511729197,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 7788445761701182043167322605196333,.leaf 12980742615400306393239302235657297,.leaf 27670117261615666221,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 27670117781306673235,.leaf 1099511730293,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.leaf 464227542978595617006261257,.leaf 12980742615400306393239302235657297,.leaf 27670117261615666221,.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 20,.leaf 20,.leaf 20,.leaf 20],.leaf 1649267509323,.leaf 1099511730293,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 1099511729197,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 24,.leaf 24,.leaf 24,.leaf 24],.split [.leaf 98313,.leaf 27670117227255924835,.split [.leaf 98313,.split [.leaf 98313,.leaf 311902889707152340993347629,.leaf 87112293902747694780671048542957386960941,.leaf 309485038067923082644000813,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 12980742615400324551754064945384457,.leaf 1099511729197,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.split [.leaf 98313,.split [.leaf 98313,.leaf 2934421388573302117276610259091141786904584949871,.leaf 2192252588025918137751086796703695099337594016119,.leaf 309485038212038270719791221,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 27670117244435795025,.leaf 1099511729197,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 24,.leaf 24,.leaf 24,.leaf 24],.split [.leaf 98313,.split [.leaf 98313,.leaf 26,.leaf 131689281231265173796420541761829386423317,.leaf 26,.leaf 27670117227255925805,.leaf 26,.leaf 18446745740156964123,.leaf 26],.split [.leaf 98313,.split [.leaf 98313,.leaf 28,.leaf 18446745765926768685,.leaf 28,.leaf 0,.leaf 28,.leaf 0,.leaf 28],.leaf 10404876595736562407912764032060443,.leaf 1099511729197,.leaf 7849292827307160125432498772610075,.leaf 1461501769360466678649082384295092716979198528539,.leaf 5212579737201734779382267702840439,.leaf 65599],.split [.leaf 98313,.leaf 26,.split [.leaf 98313,.leaf 28,.leaf 464227533755223580151484515,.leaf 28,.leaf 0,.leaf 28,.leaf 0,.leaf 28],.leaf 26,.leaf 27670117227255925877,.leaf 26,.leaf 1478628871320527681132579806261927322967540468835,.leaf 26],.split [.leaf 98313,.split [.leaf 98313,.leaf 28,.leaf 8,.leaf 28,.leaf 7829010571237087474008888440885257,.leaf 28,.leaf 8,.leaf 28],.split [.leaf 98313,.leaf 28,.leaf 8,.leaf 28,.leaf 5115255819471868587778694483281118994929205678107,.leaf 28,.leaf 8,.leaf 28],.leaf 1099511729197,.leaf 27670117227255925787,.leaf 18446745207581019235,.leaf 5192297327598064662213147230309493,.leaf 65599],.leaf 310693954375935835682998371,.split [.leaf 98313,.split [.leaf 98313,.leaf 28,.leaf 8,.leaf 28,.leaf 0,.leaf 28,.leaf 0,.leaf 28],.split [.leaf 98313,.leaf 28,.leaf 8,.leaf 28,.leaf 0,.leaf 28,.leaf 0,.leaf 28],.leaf 1099511729197,.leaf 27670117227255925859,.leaf 18446745216170953827,.leaf 1478628871320527681132579806261927322967540468855,.leaf 65599],.leaf 310693954375935835682998371],.leaf 1099511792757,.leaf 1099511727203,.leaf 65671]]

private theorem w34p42check : Rejected w34p42rules [w34p42r4,w34p42r2,w34p42r3,w34p42r6,w34p42r8,w34p42r1,w34p42r7] :=
  certify _ _ w34p42tree (by decide +kernel)

theorem w34p42 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p42rules)
    (h4 : D.c * (1-D.a) + (D.d * D.e + (-1)) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (f 15 * D.e + (D.d * (1-D.a) + (D.a * D.g + (-1))))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h8 : f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    (h7 : f 68 * D.d + (f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1))))) = 0)
    : False := by
  apply w34p42check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) (by decide) h8
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h7

end Letac.Wide
