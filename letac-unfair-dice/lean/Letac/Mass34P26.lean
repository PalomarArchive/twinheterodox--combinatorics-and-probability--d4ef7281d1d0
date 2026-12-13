module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P172

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p26r5 : List Pick := [((Quad.plus mcb (Quad.plus mdg (Quad.opposite mI))),[])]
def w34p26r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])])))
def w34p26r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p26r6 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p26r7 : List Pick := (choose 67 ma (choose 65 mg (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])])))
def w34p26r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])]))))
def w34p26r8 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))

def w34p26rules : Rules := [[44, 134], [18, 102, 106], [52, 126], [52, 130], [18, 46, 52], [20, 106], [38, 126], [40, 98], [46, 148], [38, 130], [38, 102], [40, 126], [20, 52], [26, 126], [26, 46, 98]]

private def w34p26tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 311902889707152340993347665,.leaf 5192297332433768300960750810271825,.leaf 87112298993632505297240252898322445209681,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 2203670524990578143480935512414217824108007296081,.leaf 1099511729233,.leaf 2203670524990578143480935512414217823008495799377,.leaf 309485037779692715082091547,.leaf 2203670569907850658174302406292088356328706247761,.leaf 65635],.leaf 310693963311076925155412031,.split [.leaf 98313,.split [.leaf 98313,.leaf 9281504127565257054759623211427665310079015865273805806392624136499424635296268349912612587285222516756599,.leaf 1649267509287,.leaf 309485037779693277722808437,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 310693963311076942335282293,.leaf 1099511729233,.leaf 27670117227255925877,.leaf 18446745233350822933,.leaf 2,.leaf 2],.leaf 310693963311076925155412085,.split [.leaf 98313,.split [.leaf 98313,.leaf 4,.leaf 6,.leaf 4,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 130668434191349754048739672946109510159423,.leaf 1099511729233,.leaf 27670117227255925823,.leaf 18446745233350822933,.leaf 2,.leaf 2],.leaf 8,.leaf 8],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 2197961533879472018165407155364918932679329681435,.leaf 5192297332433768300959651298644049,.leaf 87112293801335646762412696424320642224209,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 131689281231265337001397542825496305307673,.leaf 5192297332433768300959651298644049,.leaf 824359290264651660923905632763574073817305230798108706759675985,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 1099511729233,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 32974524731175448134190842503954025988130528058842846549225960407702327311141282923182920715,.leaf 61491388692499653469642682294624008369200506731663430683,.leaf 10433499774777337635066741133565818861502355532567424825104745097172233,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.leaf 10406540032191318903507506611445255779349161768602649663480964281635887,.leaf 27670117261615666257,.split [.leaf 98313,.leaf 64217962356299470287403403017756461877495098752877628056537949192892357277351996491412549483999351640529449,.leaf 406176955309099647467100594122211183269775481925105770236133144089887020062753,.leaf 2923003363135239571150130601664194279803673745453,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 27606985806573146863191079755877671013051481024573743027462463820175387,.leaf 1099511797787,.leaf 18446745757336836159,.leaf 1099511732287,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 309485037779693277722808437,.leaf 1649267541001,.leaf 65581,.leaf 18446745757336834349,.leaf 65653],.leaf 311902889563037161507359747,.leaf 1099511729233,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117261615666257,.leaf 12980742615400306393239302235657261,.leaf 27670117261615666257,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 1649267509287,.leaf 309485037779693277722808437,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117261615666257,.leaf 12980742615400306393239302235657261,.leaf 27670117261615666257,.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 20,.leaf 20,.leaf 20,.leaf 20],.leaf 1649267509287,.leaf 1099511730293,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 1099511729233,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 24,.leaf 24,.leaf 24,.leaf 24],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 311902889707152340993347665,.leaf 10384594500453605750837415375966289,.leaf 309485038067923082644000849,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 12980742615400324551754064945384457,.leaf 1099511729233,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 27670117227255924799,.split [.leaf 98313,.split [.leaf 98313,.leaf 1472919750902116953845983984084161471662509887607,.leaf 2192252588025918137751086796703695099337594016119,.leaf 309485038212038270719791221,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 27670117244435794989,.leaf 1099511729233,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 24,.leaf 24,.leaf 24,.leaf 24],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 26,.leaf 309485038212038850540310609,.leaf 26,.leaf 0,.leaf 26,.leaf 0,.leaf 26],.leaf 87452576168256586434819977101368413555739,.leaf 1099511729233,.leaf 310693963671364912524921883,.leaf 1467210802326311683120827080851388561702881954843,.leaf 5212579737201734779382267702840439,.leaf 65635],.split [.leaf 98313,.leaf 28,.leaf 131689281231265173796420541761829386423317,.leaf 28,.leaf 27670117227255925841,.leaf 28,.leaf 18446745740156964123,.leaf 28],.split [.leaf 98313,.leaf 28,.split [.leaf 98313,.leaf 26,.leaf 464227533755223580151484479,.leaf 26,.leaf 0,.leaf 26,.leaf 0,.leaf 26],.leaf 28,.leaf 27670117227255925877,.leaf 28,.leaf 1478628871320527681132579806261927322967540468799,.leaf 28],.split [.leaf 98313,.split [.leaf 98313,.leaf 26,.leaf 6,.leaf 26,.leaf 37067239548447912118363554391405386642103218006921482267,.leaf 26,.leaf 6,.leaf 26],.split [.leaf 98313,.leaf 26,.leaf 6,.leaf 26,.leaf 3653754269933811102315455481975219884119466151963,.leaf 26,.leaf 6,.leaf 26],.leaf 1099511729233,.leaf 27670117227255925787,.leaf 5253144396830811628468554768223295,.leaf 5192297327598064662213147230309493,.leaf 65635],.split [.leaf 98313,.split [.leaf 98313,.leaf 26,.leaf 6,.leaf 26,.leaf 0,.leaf 26,.leaf 0,.leaf 26],.split [.leaf 98313,.leaf 26,.leaf 6,.leaf 26,.leaf 0,.leaf 26,.leaf 0,.leaf 26],.leaf 1099511729233,.leaf 27670117227255925823,.leaf 18446745216170953791,.leaf 1478628871320527681132579806261927322967540468855,.leaf 65635],.leaf 310693954375935835682998335,.leaf 310693954375935835682998335],.leaf 1099511792757,.leaf 1099511727167,.leaf 65671]]

private theorem w34p26check : Rejected w34p26rules [w34p26r5,w34p26r1,w34p26r3,w34p26r6,w34p26r7,w34p26r2,w34p26r8] :=
  certify _ _ w34p26tree (by decide +kernel)

theorem w34p26 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p26rules)
    (h5 : D.c * (1-D.a) + (D.d * D.g + (-1)) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.d * (1-D.a) + (D.a * D.e + (-1))))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1))))) = 0)
    (h8 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    : False := by
  apply w34p26check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h8

end Letac.Wide
