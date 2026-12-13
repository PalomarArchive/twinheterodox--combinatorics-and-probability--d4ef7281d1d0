module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P97

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p94r3 : List Pick := (choose 23 mg [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])])
def w34p94r1 : List Pick := (choose 13 mc (choose 10 mt [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p94r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p94r5 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p94r6 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))
def w34p94r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))
def w34p94r4 : List Pick := (choose 48 mc (choose 46 ma (choose 45 mt (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])]))))
def w34p94r7 : List Pick := (choose 82 mdH (choose 81 maH (choose 79 mgH (choose 78 meH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])])))))

def w34p94rules : Rules := [[46, 115], [6, 162], [20, 164], [4, 92], [46, 96], [10, 98], [12, 98], [34, 122], [20, 106], [40, 46], [26, 46]]

private def w34p94tree : Tree :=
  .split [.leaf 98313,.split [.leaf 98313,.split [.leaf 1478628827424097196599470229454124035368005208181,.split [.leaf 98313,.split [.leaf 0,.split [.leaf 98311,.leaf 27670117777011708939,.leaf 620278146383795569002922024024009589278036644118394277065725451,.split [.leaf 98313,.leaf 1649267510293,.leaf 1649267508305,.split [.leaf 98307,.leaf 1649267508317,.leaf 174140463958924054812939478582290107166738518148446902627439305312093448771587,.leaf 1099511729161,.leaf 72468337680989981906337729354883433015597871893201193881358843408293213,.leaf 6901746975103364091534982565674635363004271913440056418753087786783819,.leaf 18446745765926767691,.leaf 1099511729233,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 0,.split [.leaf 98311,.leaf 464227533539051386448188461,.leaf 7788445605749751312880167658034495,.leaf 309485028700436394584151043,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 0,.leaf 14,.leaf 0,.leaf 14],.leaf 16,.leaf 16],.leaf 18,.leaf 18],.leaf 20,.leaf 20]]

private theorem w34p94check : Rejected w34p94rules [w34p94r3,w34p94r1,w34p94r2,w34p94r5,w34p94r6,w34p94r0,w34p94r4,w34p94r7] :=
  certify _ _ w34p94tree (by decide +kernel)

theorem w34p94 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p94rules)
    (h3 : f 23 * D.g + (D.c * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1)))) = 0)
    (h5 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1)))) = 0)
    (h6 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (D.a * (1-D.a) + (-1))))) = 0)
    (h4 : f 48 * D.c + (f 46 * D.a + (f 45 * (1-D.c) + (f 42 * (1-D.a) + (D.d * D.g + (-1))))) = 0)
    (h7 : f 82 * D.d + (f 81 * D.a + (f 79 * D.g + (f 78 * D.e + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1)))))) = 0)
    : False := by
  apply w34p94check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 23)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) D.rep_mc (hf 48)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_meH (hf 78)) D.rep_mgH (hf 79)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h7

end Letac.Wide
