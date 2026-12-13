module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P44

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p92r2 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.plus mag (Quad.opposite mI)))),[])]
def w34p92r3 : List Pick := (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])]))
def w34p92r4 : List Pick := (choose 46 ma (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])]))
def w34p92r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])])))
def w34p92r5 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p92r6 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))
def w34p92r7 : List Pick := (choose 82 mdH (choose 81 maH (choose 78 meH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])]))))
def w34p92r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL (choose 1 meL [((Quad.plus mabL (Quad.opposite mIL)),[])])))))

def w34p92rules : Rules := [[44, 103], [85, 142], [18, 148], [93, 150], [18, 106], [99, 156], [20, 162], [107, 164], [44, 98, 148], [20, 106], [84, 143], [98, 157], [3, 18], [2, 5, 7, 11, 13, 18, 21, 27, 44, 47, 84, 93, 98, 102, 107, 141, 142, 149, 151, 155, 156, 163, 165], [10, 27], [12, 84], [18, 162], [2, 19], [3, 4, 6, 11, 13, 19, 20, 27, 44, 47, 84, 93, 98, 102, 107, 141, 142, 149, 151, 155, 156, 163, 165], [26, 84], [44, 92], [46, 148], [45, 102], [26, 98], [46, 92]]

private def w34p92tree : Tree :=
  .split [.split [.leaf 98313,.split [.split [.leaf 98313,.split [.leaf 0,.leaf 0,.leaf 131348998925191467770689997558621071838289,.split [.leaf 98313,.leaf 1649267508317,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2,.leaf 6,.leaf 6,.leaf 2,.leaf 2,.leaf 6,.leaf 6,.leaf 2,.leaf 2],.leaf 0,.leaf 0,.leaf 8,.leaf 8],.split [.leaf 0,.leaf 0,.split [.leaf 98313,.split [.leaf 98307,.leaf 539300645042454691576353201285098512812966598794120598811947136263583993415623887006087522382625655588663524399185,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 10,.leaf 10,.leaf 14,.leaf 14,.leaf 10,.leaf 10,.leaf 14,.leaf 14,.leaf 10,.leaf 10],.leaf 2,.leaf 2,.split [.leaf 98307,.leaf 1649267540995,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 10,.leaf 10,.leaf 14,.leaf 14,.leaf 10,.leaf 10,.leaf 14,.leaf 14,.leaf 10,.leaf 10],.leaf 1099511729233,.leaf 2,.leaf 2,.leaf 6,.leaf 6,.leaf 2,.leaf 2,.leaf 6,.leaf 6,.leaf 2,.leaf 2],.split [.leaf 98313,.leaf 1649267508317,.leaf 2,.leaf 2,.leaf 16,.leaf 16,.leaf 2,.leaf 2,.leaf 6,.leaf 6,.leaf 2,.leaf 2,.leaf 6,.leaf 6,.leaf 2,.leaf 2],.leaf 0,.leaf 0,.leaf 18,.leaf 18],.split [.leaf 0,.leaf 0,.leaf 27670117227255924745,.split [.leaf 98313,.leaf 1649267508317,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2,.leaf 6,.leaf 6,.leaf 2,.leaf 2,.leaf 6,.leaf 6,.leaf 2,.leaf 2],.leaf 0,.leaf 0,.leaf 8,.leaf 8],.leaf 6982626601382092904368415743699728842723596145755630396114480373304401,.leaf 1099511792721,.leaf 1099511727131,.leaf 65671],.split [.leaf 98313,.split [.leaf 0,.leaf 0,.leaf 310693963311076925155414061,.split [.leaf 20,.leaf 20,.split [.leaf 22,.leaf 22,.split [.leaf 24,.leaf 26,.leaf 24,.leaf 1099511728209,.leaf 24,.leaf 1099511732233,.leaf 24,.leaf 36893489831046388341,.leaf 24,.leaf 28,.leaf 24,.leaf 28,.leaf 24,.leaf 28,.leaf 24,.leaf 28,.leaf 24,.leaf 30,.leaf 24,.leaf 30,.leaf 24,.leaf 30,.leaf 24,.leaf 30,.leaf 24,.leaf 28,.leaf 24,.leaf 28,.leaf 24,.leaf 28,.leaf 24,.leaf 28],.leaf 87112293801335496855620936099079856953441,.leaf 22,.leaf 22,.leaf 32,.leaf 32,.leaf 22,.leaf 22,.leaf 14,.leaf 14,.leaf 22,.leaf 22,.leaf 14,.leaf 14],.leaf 116696725314062606429478283413105092700164125339211160776179958772054349681781,.leaf 20,.leaf 20,.leaf 4,.leaf 4,.leaf 20,.leaf 20,.leaf 6,.leaf 6,.leaf 20,.leaf 20,.leaf 6,.leaf 6],.leaf 0,.leaf 0,.leaf 8,.leaf 8],.split [.leaf 0,.leaf 0,.split [.leaf 20,.leaf 20,.leaf 211979067943321162249166524871459278223265881782527734806381516877025925343771815535068746779,.leaf 289932549745366867939295076166262478228301861199785365784298875689408623908377,.leaf 20,.leaf 20,.leaf 310693954087705489596060975,.leaf 65653,.leaf 20,.leaf 20,.leaf 6,.leaf 6,.leaf 20,.leaf 20,.leaf 6,.leaf 6],.split [.leaf 20,.leaf 20,.split [.leaf 22,.leaf 22,.split [.leaf 98311,.leaf 34,.leaf 1649267510297,.leaf 34,.leaf 110531251846214908618418790684035643535713848654169545827,.leaf 34,.leaf 36,.leaf 34,.leaf 28,.leaf 34,.leaf 28,.leaf 34,.leaf 28,.leaf 34,.leaf 28,.leaf 34,.leaf 30,.leaf 34,.leaf 30,.leaf 34,.leaf 30,.leaf 34,.leaf 30,.leaf 34,.leaf 28,.leaf 34,.leaf 28,.leaf 34,.leaf 28,.leaf 34,.leaf 28,.leaf 34],.leaf 9047961948632731176315530498167257463794195104810209493006869768631391102249177376979646979129627947155928544626851551257,.leaf 22,.leaf 22,.leaf 12,.leaf 12,.leaf 22,.leaf 22,.leaf 14,.leaf 14,.leaf 22,.leaf 22,.leaf 14,.leaf 14],.leaf 131008716456858486124672053692634090280033,.leaf 20,.leaf 20,.leaf 87452578683275216500475086527750251582563,.leaf 65653,.leaf 20,.leaf 20,.leaf 6,.leaf 6,.leaf 20,.leaf 20,.leaf 6,.leaf 6],.leaf 0,.leaf 0,.leaf 18,.leaf 18],.leaf 87112293821617896787865040799617050053729,.leaf 38,.leaf 38,.leaf 38,.leaf 38],.leaf 40,.leaf 40],.split [.split [.leaf 98313,.leaf 309485037779692693607254041,.split [.leaf 98313,.split [.leaf 98313,.leaf 232073616004199471671839983799974476678801029820731402603707439592709306910608886593686753195168272813621401654575,.leaf 2,.leaf 2,.leaf 42,.leaf 42,.leaf 2,.leaf 2,.leaf 6,.leaf 6,.leaf 2,.leaf 2,.leaf 6,.leaf 6,.leaf 2,.leaf 2],.leaf 44,.leaf 44,.leaf 18,.leaf 18,.leaf 44,.leaf 44],.leaf 18446745740156962843,.split [.leaf 98313,.leaf 46,.leaf 44,.leaf 44,.leaf 18106010042483791261473900190919346579655342097460358423703661374919824050676413725838595758294803329803037578790095130741,.leaf 46,.leaf 44,.leaf 44],.leaf 1099511792721,.leaf 1099511727131,.leaf 65671],.split [.leaf 98313,.leaf 309485028916609172402965529,.split [.leaf 98313,.leaf 1028440385680334074999576320025922677714613964401674444777558063,.leaf 44,.leaf 44,.leaf 18,.leaf 18,.leaf 44,.leaf 44],.leaf 1237940067315787147381999751,.leaf 38,.leaf 38,.leaf 38,.leaf 38],.leaf 48,.leaf 48],.split [.leaf 1649267508341,.split [.leaf 98313,.split [.leaf 0,.leaf 0,.leaf 27670117261615665197,.split [.leaf 20,.leaf 20,.leaf 1649267511371,.leaf 87112293841900307600433955985087078175861,.leaf 20,.leaf 20,.leaf 4,.leaf 4,.leaf 20,.leaf 20,.leaf 6,.leaf 6,.leaf 20,.leaf 20,.leaf 6,.leaf 6],.leaf 0,.leaf 0,.leaf 8,.leaf 8],.split [.leaf 0,.leaf 0,.leaf 27670117261615665197,.split [.leaf 20,.leaf 20,.leaf 9499760775020714973995986966135255861563842891869,.leaf 1965434660003269481924044039066454901850845750074455172555172223558410342296759932021,.leaf 20,.leaf 20,.leaf 42,.leaf 42,.leaf 20,.leaf 20,.leaf 6,.leaf 6,.leaf 20,.leaf 20,.leaf 6,.leaf 6],.leaf 0,.leaf 0,.leaf 18,.leaf 18],.split [.leaf 0,.leaf 0,.leaf 1649267508269,.split [.leaf 20,.leaf 20,.leaf 1649267511371,.leaf 131008721649155496984142937660783620953205,.leaf 20,.leaf 20,.leaf 4,.leaf 4,.leaf 20,.leaf 20,.leaf 6,.leaf 6,.leaf 20,.leaf 20,.leaf 6,.leaf 6],.leaf 0,.leaf 0,.leaf 8,.leaf 8],.leaf 38,.leaf 38,.leaf 38,.leaf 38],.leaf 40,.leaf 40]]]

private theorem w34p92check : Rejected w34p92rules [w34p92r2,w34p92r3,w34p92r4,w34p92r1,w34p92r5,w34p92r6,w34p92r7,w34p92r0] :=
  certify _ _ w34p92tree (by decide +kernel)

theorem w34p92 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p92rules)
    (h2 : D.c * (1-D.a) + (D.d * D.e + (D.a * D.g + (-1))) = 0)
    (h3 : f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h4 : f 46 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.d * (1-D.a) + (D.a * D.e + (-1))))) = 0)
    (h5 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h6 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    (h7 : f 82 * D.d + (f 81 * D.a + (f 78 * D.e + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (f 1 * D.e + (D.a * (1-D.a) + (-1)))))) = 0)
    : False := by
  apply w34p92check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mde.add (D.rep_mag.add D.rep_mI.neg))).init (f := literal f)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) D.rep_ma (hf 46)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_meH (hf 78)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0

end Letac.Wide
