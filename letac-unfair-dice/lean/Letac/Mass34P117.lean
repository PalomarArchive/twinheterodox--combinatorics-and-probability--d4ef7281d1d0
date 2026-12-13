module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P113

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p117r2 : List Pick := (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])])
def w34p117r1 : List Pick := (choose 12 md (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p117r3 : List Pick := (choose 26 md (choose 23 mg [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])]))
def w34p117r6 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p117r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p117r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))
def w34p117r7 : List Pick := (choose 82 mdH (choose 81 maH (choose 79 mgH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])]))))

def w34p117rules : Rules := [[35, 58], [10, 98], [12, 98], [46, 68], [18, 106], [24, 98], [34, 59], [6, 162], [34, 164], [34, 52], [24, 34]]

private def w34p117tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.split [.leaf 98311,.leaf 1443030425044402974585711974427579776367304916791304357486826619,.leaf 130668434171067187284740603934855313593887,.leaf 36971456384891425180647732439330239964715043998645982295,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 0,.leaf 6,.leaf 0,.leaf 6,.leaf 0],.leaf 8,.leaf 8],.leaf 131008716456858484915736218072936154761243,.leaf 1099511728227],.split [.leaf 98313,.leaf 87792855878181863193118332353355697981539,.split [.leaf 98313,.leaf 10,.leaf 88133143417117097054197020754626052656155,.leaf 10],.leaf 1099511728227],.leaf 1099511792667],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 12,.split [.leaf 98311,.leaf 4322663988834799779357157191419963907872731188372331931435406473,.split [.leaf 98307,.leaf 1649267541003,.leaf 304893024207627149677418281559442688448595,.leaf 65185154202238833926484144006433057784472395942036470126132564019061649390645076875031025673,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.split [.leaf 98307,.leaf 211979072799993507248643452448859731124888077386777269583534288399906675080269834414071257115,.leaf 1649267508227,.leaf 87112293963594785774092351522311294228739,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 12,.split [.leaf 98311,.leaf 2262568816218547360337869121775494249140270455454174200727770419,.leaf 3653754182140963113991087687593118155863549350975,.split [.leaf 98307,.leaf 130668434171067186075806209467076791343143,.leaf 1649267508227,.leaf 87112293923029949641826959608284811727911,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 12,.leaf 6,.leaf 12,.leaf 6],.leaf 8,.leaf 8],.leaf 18,.leaf 18],.leaf 20,.leaf 20]]

private theorem w34p117check : Rejected w34p117rules [w34p117r2,w34p117r1,w34p117r3,w34p117r6,w34p117r4,w34p117r0,w34p117r7] :=
  certify _ _ w34p117tree (by decide +kernel)

theorem w34p117 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p117rules)
    (h2 : f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1))) = 0)
    (h1 : f 12 * D.d + (f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (D.c * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (D.a * (1-D.a) + (-1))))) = 0)
    (h7 : f 82 * D.d + (f 81 * D.a + (f 79 * D.g + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    : False := by
  apply w34p117check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_md (hf 12)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_mgH (hf 79)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h7

end Letac.Wide
