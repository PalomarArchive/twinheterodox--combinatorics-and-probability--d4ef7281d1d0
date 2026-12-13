module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P62

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p46r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p46r6 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p46r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p46r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p46r7 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))
def w34p46r8 : List Pick := (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))
def w34p46r4 : List Pick := (choose 41 mc (choose 39 ma (choose 38 mt (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])]))))
def w34p46r5 : List Pick := (choose 48 mc (choose 46 ma (choose 45 mt (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])]))))

def w34p46rules : Rules := [[44, 117], [18, 148], [98, 122], [45, 116], [34, 52], [44, 78], [44, 82], [20, 148], [20, 122], [18, 92], [44, 96], [26, 140], [26, 142], [26, 76, 84], [44, 92], [26, 114], [18, 26, 44], [34, 106], [40, 98], [40, 44], [18, 40, 46], [18, 52, 122], [20, 106], [18, 26, 40]]

private def w34p46tree : Tree :=
  .split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 0,.leaf 0,.split [.leaf 98313,.leaf 7829010571237078394752572237877263,.leaf 131008716456858636031473109446419141430281,.leaf 309485037851750833105999131,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 1099511728171,.leaf 0,.leaf 0,.leaf 4,.leaf 4],.split [.leaf 98313,.leaf 465436468726153167539079185,.leaf 6,.leaf 6,.leaf 4,.leaf 4,.leaf 6,.leaf 6],.leaf 1099511727149,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.split [.leaf 98313,.split [.leaf 0,.leaf 0,.leaf 32974526681433122756702445634610738834540964051910625078179289125886966149716033182546202657,.split [.leaf 98313,.leaf 1649267543049,.leaf 1649267508305,.split [.leaf 98313,.leaf 1649267508341,.leaf 175045079330430805169058070742751163010953494628957495750832608581185643288579,.leaf 65185154209826979919047174282970475278845324543059332418147578780365606001176137211930908751,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 0,.leaf 0,.leaf 16,.leaf 16],.split [.leaf 98313,.leaf 2936769106116085893878357064353335961160336019095421626682200643329624258822124146691,.leaf 6,.leaf 6,.leaf 16,.leaf 16,.leaf 6,.leaf 6],.split [.leaf 0,.leaf 0,.leaf 131349006632507576550126628557664494454793,.leaf 88133140820968665368913120514924842420307,.leaf 0,.leaf 0,.leaf 16,.leaf 16],.leaf 8,.leaf 8,.leaf 8,.leaf 8],.split [.leaf 98313,.leaf 36971457121351104969341112493397225531012313772906875985,.leaf 1649267508269,.split [.leaf 0,.leaf 0,.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267512341,.leaf 27670117794191576109,.split [.leaf 98313,.leaf 175045079357390758263985311721061830369501583419138230608253440071052365503495,.leaf 1649267512437,.leaf 175045086205217833605235029931492671013756494115034328591299872590190493146157,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 1649267509323,.leaf 87112293801335654015967542052856679993383,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.split [.leaf 98313,.leaf 464227533466993736575683701,.leaf 46116861300965444689,.split [.leaf 98313,.leaf 1649267508341,.leaf 464227533466993736575683701,.split [.leaf 98313,.leaf 464227534043454523238847605,.leaf 1649267512437,.leaf 154515322779851059318227266984273477766314745989847356506718394877125754319309718324220961675452665369438774729737,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 0,.leaf 0,.leaf 16,.leaf 16],.leaf 8,.leaf 8,.leaf 8,.leaf 8],.split [.leaf 98313,.split [.leaf 0,.leaf 0,.split [.leaf 98313,.leaf 22,.leaf 24,.leaf 22,.split [.leaf 98313,.leaf 231472407415159387757354761543139615224685518705295129500260950961256944355110213265853393003771697708069122349083,.leaf 232036515479328496101449833018105953599738033523049238460612090014830684149787,.split [.leaf 98313,.leaf 7788445602122973998151420965130249,.leaf 12980742460657810705938783253175579,.leaf 26,.leaf 28,.leaf 28,.leaf 28,.leaf 28,.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 28,.leaf 28,.leaf 28,.leaf 28],.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 22,.leaf 24,.leaf 22],.leaf 30,.leaf 0,.leaf 0,.leaf 4,.leaf 30],.split [.leaf 98313,.leaf 30,.leaf 6,.leaf 6,.leaf 4,.leaf 30,.leaf 6,.leaf 6],.leaf 18518803334194891783,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.split [.leaf 98313,.leaf 32,.leaf 464227542762422800532704319,.leaf 32,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 65581,.leaf 65653],.leaf 34,.leaf 34],.split [.leaf 98313,.leaf 36,.split [.leaf 98313,.split [.leaf 98313,.leaf 38,.leaf 40,.leaf 38,.split [.leaf 98313,.leaf 131349001440210413366002184915270093574667,.leaf 6,.leaf 6,.leaf 7788445764119042689595251580014603,.leaf 42,.leaf 6,.leaf 6],.leaf 38,.leaf 40,.leaf 38],.leaf 44,.leaf 44,.split [.leaf 98313,.leaf 38,.split [.leaf 98313,.leaf 30,.leaf 6,.leaf 6,.leaf 3653754226037393456547472692057912597942647263241,.leaf 30,.leaf 6,.leaf 6],.leaf 38,.leaf 130668441959512631038422072447351287582485,.leaf 38,.split [.leaf 98313,.leaf 30,.leaf 6,.leaf 6,.leaf 1478628740311811285121646484666126890498514817107,.leaf 30,.leaf 6,.leaf 6],.leaf 38],.leaf 46,.leaf 44,.leaf 44],.leaf 36],.leaf 65635]

private theorem w34p46check : Rejected w34p46rules [w34p46r2,w34p46r6,w34p46r1,w34p46r3,w34p46r7,w34p46r8,w34p46r4,w34p46r5] :=
  certify _ _ w34p46tree (by decide +kernel)

theorem w34p46 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p46rules)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h7 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h8 : f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h4 : f 41 * D.c + (f 39 * D.a + (f 38 * (1-D.c) + (f 35 * (1-D.a) + (D.d * D.e + (-1))))) = 0)
    (h5 : f 48 * D.c + (f 46 * D.a + (f 45 * (1-D.c) + (f 42 * (1-D.a) + (D.d * D.g + (-1))))) = 0)
    : False := by
  apply w34p46check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) (by decide) h8
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) D.rep_mc (hf 41)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) D.rep_mc (hf 48)) (by decide) h5

end Letac.Wide
