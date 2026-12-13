module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P139

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p28r1 : List Pick := (choose 13 mc (choose 10 mt [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p28r6 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p28r2 : List Pick := (choose 20 mc (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])])))
def w34p28r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p28r7 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))
def w34p28r8 : List Pick := (choose 67 ma (choose 65 mg (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])])))
def w34p28r4 : List Pick := (choose 41 mc (choose 39 ma (choose 38 mt (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])]))))
def w34p28r5 : List Pick := (choose 48 mc (choose 46 ma (choose 45 mt (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])]))))

def w34p28rules : Rules := [[47, 114], [98, 122], [46, 115], [30, 134], [20, 52], [34, 122], [46, 92], [46, 96], [46, 78], [46, 82], [34, 134], [30, 78], [44, 82], [40, 116], [40, 126], [40, 130], [40, 70, 90], [30, 40, 46], [20, 106], [26, 98], [26, 30, 44], [26, 46], [30, 52, 122], [34, 106], [26, 30, 40]]

private def w34p28tree : Tree :=
  .split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 465436468726153167539079185,.leaf 0,.leaf 2,.leaf 0,.leaf 2,.leaf 0],.split [.leaf 4,.split [.leaf 98313,.leaf 8749599202232535442067005468665518296191247028715990640424895934152084657298317874205,.leaf 131008716456858636031473109446419141430281,.leaf 309485037779693239068070937,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 4,.leaf 13857415055172290026664852016953187861248943009481676273554028109041781,.leaf 4,.leaf 2,.leaf 4,.leaf 2],.leaf 1099511727185,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 2936769106116085893878357064353335961160336019095421626682200643329624258822124146691,.leaf 0,.leaf 10,.leaf 0,.leaf 10,.leaf 0],.split [.leaf 4,.leaf 7808728012935560351274046876356619,.leaf 4,.split [.leaf 98313,.leaf 465436486668493533227354123,.leaf 1649267508269,.split [.leaf 98313,.leaf 464227533899338751047470197,.leaf 1649267513369,.split [.leaf 98313,.leaf 1649267509365,.leaf 175045079330430811596810630902620317615460878487275023096615427133745762737155,.leaf 1920252378140112995811641475073400778029379651400495386585902718065909260918515867534099266633243691,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 20,.leaf 20,.leaf 20,.leaf 20],.leaf 4,.leaf 10,.leaf 4,.leaf 10],.split [.leaf 4,.leaf 46116861300965541897,.leaf 4,.leaf 88133140820968665368913120514924842420271,.leaf 4,.leaf 10,.leaf 4,.leaf 10],.leaf 8,.leaf 8,.leaf 8,.leaf 8],.split [.leaf 98313,.leaf 1649267508305,.leaf 36971457121351104969341112493397225531012313772906875949,.split [.leaf 4,.split [.leaf 98313,.split [.leaf 98313,.leaf 175045079357390751836232751561192675764994199560820703262470621518492246054919,.leaf 1649267511413,.leaf 2936769221003559705767503849093159146092747291433809371407801633121383154436456814673,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 24,.leaf 24,.leaf 24,.leaf 24,.leaf 22,.leaf 22,.leaf 22,.leaf 22],.leaf 1649267509287,.leaf 2923003407712224364366569948080102225005152145489,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 4,.split [.leaf 98313,.leaf 18173039321610498620610887634979921,.leaf 46116861300965444653,.split [.leaf 98313,.leaf 464227533755224129907265653,.leaf 1649267511413,.split [.leaf 98313,.leaf 1649267509365,.leaf 464227533755224129907265653,.leaf 155116549681041158488579938096141465650301214552815771790914939009185229882697450263527942838398616134452863147017,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 24,.leaf 24,.leaf 24,.leaf 24,.leaf 22,.leaf 22,.leaf 22,.leaf 22],.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 4,.leaf 10,.leaf 4,.leaf 10],.leaf 8,.leaf 8,.leaf 8,.leaf 8],.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 26,.leaf 0,.leaf 2,.leaf 0,.leaf 26,.leaf 0],.split [.leaf 4,.split [.leaf 98313,.leaf 28,.leaf 30,.leaf 28,.split [.leaf 98313,.leaf 868440683352965901353896791442449632618095181195011626355200355146894739052571,.leaf 24615714740414290948528192300839949625810208414004025371,.split [.leaf 98313,.leaf 17281327664836212093577733312578734074930016625495244444042787068975167,.leaf 31111780716460654254248668953683176759705938650601796575967805039582491,.leaf 32,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 28,.leaf 30,.leaf 28],.leaf 4,.leaf 26,.leaf 4,.leaf 2,.leaf 4,.leaf 26],.leaf 18518803334194891783,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.split [.leaf 98313,.leaf 217780727911555434777638339928981097221219,.leaf 34,.leaf 34,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 65617,.leaf 65653],.leaf 36,.leaf 36],.split [.leaf 98313,.leaf 38,.split [.leaf 98313,.split [.leaf 98313,.leaf 40,.leaf 42,.leaf 42,.split [.leaf 98313,.leaf 0,.leaf 2209379559657827336088640046710003386390585348619,.leaf 0,.leaf 7788445764119042689595251580014603,.leaf 0,.leaf 44,.leaf 0],.leaf 40,.leaf 42,.leaf 42],.leaf 46,.leaf 46,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 26,.leaf 0,.leaf 134859609822705013523261276730561693130110829504915312649,.leaf 0,.leaf 26,.leaf 0],.leaf 42,.leaf 42,.leaf 130668441959512631038422072447351287582485,.split [.leaf 98313,.leaf 0,.leaf 26,.leaf 0,.leaf 7788445764119033754453612351787311,.leaf 0,.leaf 26,.leaf 0],.leaf 42,.leaf 42],.leaf 48,.leaf 46,.leaf 46],.leaf 38],.leaf 65599]

private theorem w34p28check : Rejected w34p28rules [w34p28r1,w34p28r6,w34p28r2,w34p28r3,w34p28r7,w34p28r8,w34p28r4,w34p28r5] :=
  certify _ _ w34p28tree (by decide +kernel)

theorem w34p28 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p28rules)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h7 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h8 : f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h4 : f 41 * D.c + (f 39 * D.a + (f 38 * (1-D.c) + (f 35 * (1-D.a) + (D.d * D.e + (-1))))) = 0)
    (h5 : f 48 * D.c + (f 46 * D.a + (f 45 * (1-D.c) + (f 42 * (1-D.a) + (D.d * D.g + (-1))))) = 0)
    : False := by
  apply w34p28check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) (by decide) h8
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) D.rep_mc (hf 41)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) D.rep_mc (hf 48)) (by decide) h5

end Letac.Wide
