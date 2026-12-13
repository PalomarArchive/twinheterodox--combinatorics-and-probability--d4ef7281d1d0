module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P177

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p40r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p40r3 : List Pick := (choose 26 md (choose 23 mg [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])]))
def w34p40r4 : List Pick := (choose 41 mc (choose 38 mt (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])])))
def w34p40r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p40r7 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))
def w34p40r8 : List Pick := (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))
def w34p40r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))

def w34p40rules : Rules := [[101, 140], [46, 148], [70, 122], [100, 141], [10, 70], [12, 100], [34, 106], [76, 122], [12, 98], [82, 114], [82, 116], [98, 122], [10, 100], [82, 142], [70, 82, 100], [34, 52], [40, 46], [40, 70, 98], [40, 100], [52, 76], [40, 116], [40, 70, 82]]

private def w34p40tree : Tree :=
  .split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 464227542834480394570633737,.leaf 0,.leaf 2,.leaf 0,.leaf 2,.leaf 0],.split [.leaf 98313,.leaf 0,.leaf 30533461606411968758814789493650627112416818068578308881658752540309610890374862877528348895039624374895205740851840292687129816885181393572875,.leaf 0,.leaf 2,.leaf 0,.leaf 2,.leaf 0],.leaf 311902879907320084411026549,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.split [.leaf 98313,.split [.leaf 6,.split [.leaf 98311,.leaf 3653754225356823652103198479001104302825202063371,.leaf 1649267541003,.leaf 87792858535177368946843686280031776086097,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 6,.leaf 1099511729269,.leaf 6,.leaf 2,.leaf 6,.leaf 2],.leaf 131008719053007065298887067826279856278537,.leaf 311902879907320084411026549,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 1099511727149,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 464227542834480394570633737,.leaf 0,.leaf 2,.leaf 0,.leaf 2,.leaf 0],.leaf 464227533466993736575683605,.leaf 1957846630255080741841131849026086171081234239736021434885552520472304581211331170315,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.split [.leaf 98313,.split [.leaf 6,.leaf 36875675442132175570245537627954750050538507280106722637,.leaf 6,.leaf 435561437548659966571895445863069642757493,.leaf 6,.leaf 2,.leaf 6,.leaf 2],.split [.leaf 6,.leaf 411376176684882539942325098164059063352250578873067742490072091,.leaf 6,.leaf 1645504619099936209901260710798420317801297386250156291188200565,.leaf 6,.leaf 2,.leaf 6,.leaf 2],.split [.leaf 6,.leaf 304893011226884692646395410759239472321581,.leaf 6,.leaf 464227533611108357715890189,.leaf 6,.leaf 2,.leaf 6,.leaf 2],.leaf 14,.leaf 14,.leaf 14,.leaf 14],.split [.leaf 98313,.leaf 7808728161633426652270455423141915,.leaf 2203670742431013283238998086086675653524057099309,.leaf 464227533466993736575683605,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.leaf 1649267508287,.split [.leaf 98313,.leaf 197240887823120799521979622178948792934921015139035097512869433290694459268839751152168287291504903475793929,.leaf 36875680528843212009732392701732919800178027657460551689,.leaf 24615711817410928493866295170531165785100415873507758089,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.split [.leaf 98313,.leaf 1649267508245,.split [.leaf 6,.split [.leaf 98311,.leaf 59630968125381015591905400814691057387300124442856914906712132048008494082494723591484103237995903284517177,.leaf 1649267541003,.leaf 24519930868942731328501062617895152247237839632765917241,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 6,.leaf 87112293801335646762412768480836643263551,.leaf 6,.leaf 2,.leaf 6,.leaf 2],.split [.leaf 6,.leaf 27670117227255926829,.leaf 6,.leaf 130668434211632000447415351112745028259901,.leaf 6,.leaf 2,.leaf 6,.leaf 2],.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.leaf 18,.leaf 20,.leaf 18,.leaf 22,.leaf 18,.leaf 20,.leaf 18],.split [.leaf 98313,.leaf 18,.leaf 20,.leaf 18,.split [.leaf 6,.split [.leaf 98311,.leaf 134859611272788409336788289699918550959007785438205319251,.leaf 1649267541003,.leaf 155116568029030364087482996991728841777258632967566313763207322300079425680559553653444474773456852726173711767629,.leaf 24,.leaf 24,.leaf 24,.leaf 24,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 24,.leaf 24,.leaf 24,.leaf 24],.leaf 6,.leaf 26,.leaf 6,.leaf 2,.leaf 6,.leaf 2],.leaf 18,.leaf 20,.leaf 18],.split [.leaf 98313,.leaf 18,.leaf 20,.leaf 18,.leaf 22,.leaf 18,.leaf 20,.leaf 18],.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.leaf 131349001419928004971266606331293767633931,.leaf 28,.leaf 28,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 65599,.leaf 65599],.leaf 30,.leaf 30],.split [.leaf 98313,.leaf 32,.split [.leaf 98313,.split [.leaf 98313,.leaf 34,.leaf 36,.leaf 36,.leaf 466645394041365746549852193,.leaf 34,.leaf 36,.leaf 36],.leaf 38,.leaf 38,.split [.leaf 98313,.split [.leaf 98313,.leaf 18,.leaf 40,.leaf 40,.leaf 22,.leaf 18,.leaf 40,.leaf 40],.leaf 36,.leaf 36,.split [.leaf 98313,.leaf 18,.leaf 40,.leaf 40,.leaf 464227542690365773430459437,.leaf 18,.leaf 40,.leaf 40],.leaf 65557,.leaf 36,.leaf 36],.leaf 42,.leaf 38,.leaf 38],.leaf 32],.leaf 65635]

private theorem w34p40check : Rejected w34p40rules [w34p40r2,w34p40r3,w34p40r4,w34p40r6,w34p40r7,w34p40r8,w34p40r0] :=
  certify _ _ w34p40tree (by decide +kernel)

theorem w34p40 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p40rules)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (D.c * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h4 : f 41 * D.c + (f 38 * (1-D.c) + (f 35 * (1-D.a) + (D.d * D.e + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h8 : f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (D.a * (1-D.a) + (-1))))) = 0)
    : False := by
  apply w34p40check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mt (hf 38)) D.rep_mc (hf 41)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) (by decide) h8
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0

end Letac.Wide
