module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis25P15

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p142r3 : List Pick := (choose 22 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p142r5 : List Pick := (choose 43 me [((Quad.plus mcb (Quad.plus mdg (Quad.opposite mI))),[])])
def w34p142r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p142r2 : List Pick := (choose 20 mc (choose 17 mt (choose 15 me [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])])))
def w34p142r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p142r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 1 meL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))
def w34p142r4 : List Pick := (choose 41 mc (choose 39 ma (choose 38 mt (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])]))))
def w34p142r7 : List Pick := (choose 68 md (choose 67 ma (choose 65 mg (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])]))))

def w34p142rules : Rules := [[24, 44], [26, 44], [70, 131], [30, 134], [79, 136], [71, 130], [30, 78], [25, 82], [10, 41], [12, 98], [20, 106], [40, 44, 86]]

private def w34p142tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 24615712548161834271614070626338507375960281391682391579,.leaf 4384505175031022600149900241696859917750246706257,.leaf 1099511727239,.leaf 5192297330015925740987211663378459,.leaf 1099511728191,.leaf 65635,.leaf 65671],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98311,.leaf 3653754226037388264250459414716150022359704736851,.split [.leaf 98313,.split [.leaf 4,.leaf 4,.leaf 61395604855282171524964116691108281857758160310675545121,.leaf 6982626598168192583262554379209513201598051170427411674922664083953745,.leaf 4,.leaf 4,.leaf 6,.leaf 6,.leaf 4,.leaf 4,.leaf 8,.leaf 8,.leaf 4,.leaf 4,.leaf 8,.leaf 8],.split [.leaf 98313,.leaf 1649267545097,.leaf 10,.leaf 10,.leaf 6,.leaf 6,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 10,.leaf 10],.leaf 7307508492908652831416546562017920716567440758793,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 1099511729197,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 24615711817410928493863699021954409412430082379184411211,.leaf 309485038067923632399650879,.leaf 20,.leaf 20,.leaf 20,.leaf 20],.split [.leaf 98313,.leaf 49143494879327208897445711965672128739011768795522062660071250885007850632237466721598968147,.leaf 116244412438519608703652154382002053974348800250941362350270339727545732239443,.leaf 309485038067923632399650879,.leaf 20,.leaf 20,.leaf 20,.leaf 20],.leaf 1099511727239,.leaf 22,.leaf 1099511728155,.leaf 22,.leaf 65671],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0]]]

private theorem w34p142check : Rejected w34p142rules [w34p142r3,w34p142r5,w34p142r1,w34p142r2,w34p142r6,w34p142r0,w34p142r4,w34p142r7] :=
  certify _ _ w34p142tree (by decide +kernel)

theorem w34p142 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p142rules)
    (h3 : f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h5 : f 43 * D.e + (D.c * (1-D.a) + (D.d * D.g + (-1))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (D.a * D.e + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (f 15 * D.e + (D.d * (1-D.a) + (D.a * D.g + (-1))))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 1 * D.e + (D.a * (1-D.a) + (-1))))) = 0)
    (h4 : f 41 * D.c + (f 39 * D.a + (f 38 * (1-D.c) + (f 35 * (1-D.a) + (D.d * D.e + (-1))))) = 0)
    (h7 : f 68 * D.d + (f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1))))) = 0)
    : False := by
  apply w34p142check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 43)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) D.rep_mc (hf 41)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h7

end Letac.Wide
