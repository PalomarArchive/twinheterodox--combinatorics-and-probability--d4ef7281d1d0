module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis25P12

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p20r2 : List Pick := [((Quad.plus mce (Quad.plus mag (Quad.opposite mI))),[])]
def w34p20r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])])))
def w34p20r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p20r6 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p20r7 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))
def w34p20r5 : List Pick := (choose 48 mc (choose 46 ma (choose 45 mt (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])]))))
def w34p20r8 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))

def w34p20rules : Rules := [[98, 122], [18, 102, 106], [102, 150], [92, 114], [44, 96], [92, 116], [44, 102, 122], [20, 106], [46, 92], [96, 114], [96, 116], [20, 52], [26, 44, 102], [26, 114], [106, 116]]

private def w34p20tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267543049,.leaf 131348998844061979262884587789429296499739,.split [.leaf 98313,.leaf 24807273040686283580931975694795315139544869238516977691,.leaf 1649267508245,.leaf 1099511730293,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 7829010424957063300638736826600455,.leaf 65557,.leaf 2,.leaf 2],.leaf 310693963311076933745346585,.leaf 1099511728245,.leaf 5212579732366012765947643285375055,.split [.leaf 98313,.leaf 1649267543049,.leaf 310693963311076950925216777,.split [.leaf 98313,.leaf 2197961533879469442299382655899424575293449474087,.leaf 1649267508245,.leaf 1099511730293,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 24615711817410929854995864266486571458027624736837766241,.leaf 65557,.leaf 2,.leaf 2],.leaf 7829010727188517916066740978223111,.leaf 1099511728263],.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267543049,.split [.leaf 98313,.split [.leaf 98313,.leaf 88133140820968820111418031187472089681947,.leaf 310693963311077509270933529,.split [.leaf 98313,.leaf 27670117244435795977,.leaf 310693954808281395615602691,.leaf 18446745757336836105,.leaf 117149041613519868965412161892963537644654514739646252259033122621357174265865,.leaf 1099511732233,.leaf 18446745791696640009,.leaf 65653,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.split [.leaf 98313,.leaf 24807273771437145802523804527868768797325802653448474649,.leaf 310693963311077509270933529,.split [.leaf 98313,.leaf 1950258079442487144721845253343396906591328490600739907531718498311416205635680835593,.leaf 85455581947909897514931329645935193778346822191233545024266720621172543983225922186445062045649797574329117458352295611591521167453468177700891,.leaf 1472919708366820987316779148640370392695832680475,.leaf 232488845609240653419725474224047800777577671027299811768340918568800444127241,.leaf 1099511732233,.leaf 18446745791696640009,.leaf 65653,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 1099511730293,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267509329,.leaf 3653754225356821055954609633360365931513474290715,.split [.leaf 98313,.leaf 464227534043454016432740445,.leaf 310693954808281395615602691,.leaf 5232862296712197305390633089996809,.leaf 551084785765213977854999129511263060068361923858608890378389824469360548442562858928351969718802525,.leaf 1099511732233,.leaf 18446745791696640009,.leaf 65653,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 1649267508245,.leaf 1099511730293,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 14,.leaf 14,.leaf 14,.leaf 14],.split [.leaf 98313,.leaf 1649267543049,.split [.leaf 98313,.split [.leaf 98313,.leaf 311902889130691571509988373,.leaf 10433500186153476965370415379767381160302646524659290122798628906012693,.leaf 621885084619614281089332097671337192418020164418960308270337283,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.split [.leaf 98313,.leaf 311902889130691571509988373,.leaf 87792858454047728114384788893605052911125,.leaf 621885084619614281089332097671337192418020164418960308270337283,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 1099511730293,.leaf 87792858454047884065806439923906926184449,.leaf 826627080679122033065572803599106800469248786139030272253120793019569736134988884272847762930044973,.leaf 1099511727131,.leaf 10425159155247006919523173987946631],.split [.leaf 98313,.split [.leaf 98313,.leaf 130668434292761643697725095094307273151515,.leaf 36779895195869842195365019580312624935270749452908991515,.leaf 24807273765728154691417719777153574440788489294709854235,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 1649267508245,.leaf 1099511730293,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 1099511728245,.leaf 22,.leaf 22,.leaf 22,.leaf 22],.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267543049,.leaf 27670117244435794953,.split [.leaf 98313,.leaf 174905144507502899028276507334108837548131,.leaf 1649267508245,.leaf 18446745224760955015,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 27670117227255924763,.leaf 1099511728245,.leaf 22,.leaf 22,.leaf 22,.leaf 22],.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267543049,.leaf 24,.leaf 24,.split [.leaf 98313,.leaf 26,.leaf 28,.leaf 26,.leaf 2192252544810060094375357254460610643303818432521,.leaf 26,.leaf 28,.leaf 26],.leaf 65557,.leaf 24,.leaf 24],.leaf 416196978078789602279422294994463555788827567046835960270719001,.leaf 1099511728245,.split [.leaf 98313,.leaf 1649267543049,.leaf 5212579586085997815949550000638983,.leaf 5192297176482346145525598454385743,.leaf 1461501726825173287985749723654085007324894825481,.leaf 618970047601037770921970715,.leaf 5212579577623517078647141482859529,.leaf 65635],.split [.leaf 98313,.leaf 1649267543049,.leaf 24,.leaf 24,.split [.leaf 98313,.leaf 26,.leaf 28,.leaf 26,.leaf 27670117244435796013,.leaf 26,.leaf 28,.leaf 26],.leaf 65557,.leaf 24,.leaf 24],.leaf 5212579582459211638137325053118491,.leaf 5212579887108517820735911184468103],.leaf 1099511792667,.leaf 1099511727131,.leaf 65671]]

private theorem w34p20check : Rejected w34p20rules [w34p20r2,w34p20r1,w34p20r3,w34p20r6,w34p20r7,w34p20r5,w34p20r8] :=
  certify _ _ w34p20tree (by decide +kernel)

theorem w34p20 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p20rules)
    (h2 : D.c * D.e + (D.a * D.g + (-1)) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.d * (1-D.a) + (D.a * D.e + (-1))))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h5 : f 48 * D.c + (f 46 * D.a + (f 45 * (1-D.c) + (f 42 * (1-D.a) + (D.d * D.g + (-1))))) = 0)
    (h8 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    : False := by
  apply w34p20check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) D.rep_mc (hf 48)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h8

end Letac.Wide
