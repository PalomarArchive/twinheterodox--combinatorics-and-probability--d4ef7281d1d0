module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P64

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p140r3 : List Pick := (choose 23 mg [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])])
def w34p140r5 : List Pick := (choose 43 me [((Quad.plus mcb (Quad.plus mdg (Quad.opposite mI))),[])])
def w34p140r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p140r4 : List Pick := (choose 41 mc (choose 38 mt (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])])))
def w34p140r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p140r7 : List Pick := (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))
def w34p140r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))

def w34p140rules : Rules := [[46, 71], [101, 140], [46, 148], [34, 106], [100, 141], [5, 76], [10, 41], [12, 98], [40, 46], [4, 77], [12, 100], [82, 86]]

private def w34p140tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.split [.leaf 0,.split [.leaf 98313,.split [.leaf 98313,.leaf 2,.leaf 36779895230123786139743444578292183185476077253833069649,.leaf 2,.leaf 4,.leaf 2,.leaf 4,.leaf 2],.leaf 36971457115642113177672971179031155550375090270523953233,.leaf 309485037779692715082091565,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 0,.split [.leaf 98313,.leaf 1649267508287,.leaf 8049677378866905715800611076416387873234680484433,.split [.leaf 8,.split [.leaf 10,.leaf 6799341299192069732238917445876656146197423757451910293074356329606125639688079415359,.leaf 10,.leaf 620278134123829049823314667203869752948515395730147931739724149,.leaf 10,.leaf 12,.leaf 10,.leaf 12,.leaf 10,.leaf 14,.leaf 10,.leaf 14,.leaf 10,.leaf 12,.leaf 10,.leaf 12],.leaf 8,.leaf 98079718292007034200889479500009584059864697644020569717,.leaf 8,.leaf 4,.leaf 8,.leaf 4],.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 0,.leaf 5232862296712187793790934502674239,.leaf 0,.leaf 65599],.leaf 16,.leaf 16],.split [.leaf 98313,.split [.leaf 0,.split [.leaf 98313,.split [.leaf 98313,.leaf 2,.leaf 27670117802781511779,.leaf 2,.leaf 4,.leaf 2,.leaf 4,.leaf 2],.split [.leaf 8,.split [.leaf 98311,.leaf 18,.leaf 1649267541003,.leaf 18,.leaf 12,.leaf 18,.leaf 12,.leaf 18,.leaf 20,.leaf 18,.leaf 20,.leaf 18,.leaf 12,.leaf 18,.leaf 12,.leaf 18],.leaf 8,.leaf 1099511728245,.leaf 8,.leaf 4,.leaf 8,.leaf 4],.leaf 1099511727149,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 0,.split [.leaf 98313,.leaf 1649267508287,.leaf 36971457115642157074100697304420128584560087679570612305,.split [.leaf 8,.split [.leaf 10,.leaf 46857517611899214249003229754809494772628868912177169965754049885740881365852623017378734666728118066750299012008953850003696171324976764320644169252886359500977286747985983,.leaf 10,.leaf 48312226285154412548781452574757624230164561676187618936032230642129025,.leaf 10,.leaf 12,.leaf 10,.leaf 12,.leaf 10,.leaf 14,.leaf 10,.leaf 14,.leaf 10,.leaf 12,.leaf 10,.leaf 12],.leaf 8,.split [.leaf 10,.leaf 59702642135837416144248442429458432826184062840929733881303629129266933611180356446690177486328828228933695,.leaf 10,.leaf 693816009105279187597497544861637066342937616541129521721293402411149218744437382330396333002523889399364433188979,.leaf 10,.leaf 12,.leaf 10,.leaf 12,.leaf 10,.leaf 14,.leaf 10,.leaf 14,.leaf 10,.leaf 12,.leaf 10,.leaf 12],.leaf 8,.leaf 4,.leaf 8,.leaf 4],.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 0,.leaf 22,.leaf 0,.leaf 22],.leaf 16,.leaf 16]]]

private theorem w34p140check : Rejected w34p140rules [w34p140r3,w34p140r5,w34p140r2,w34p140r4,w34p140r6,w34p140r7,w34p140r0] :=
  certify _ _ w34p140tree (by decide +kernel)

theorem w34p140 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p140rules)
    (h3 : f 23 * D.g + (D.c * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h5 : f 43 * D.e + (D.c * (1-D.a) + (D.d * D.g + (-1))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h4 : f 41 * D.c + (f 38 * (1-D.c) + (f 35 * (1-D.a) + (D.d * D.e + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (D.a * (1-D.a) + (-1))))) = 0)
    : False := by
  apply w34p140check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 23)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 43)) (by decide) h5
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mt (hf 38)) D.rep_mc (hf 41)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0

end Letac.Wide
