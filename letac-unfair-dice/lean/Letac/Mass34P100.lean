module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P99

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p100r5 : List Pick := (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])])
def w34p100r1 : List Pick := (choose 13 mc (choose 10 mt [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p100r2 : List Pick := (choose 19 md (choose 15 me [((Quad.plus mcb (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p100r3 : List Pick := (choose 26 md (choose 22 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])]))
def w34p100r6 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p100r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 1 meL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))

def w34p100rules : Rules := [[10, 98], [12, 98], [85, 102], [20, 106], [20, 52], [26, 30], [84, 103], [10, 84], [12, 84], [38, 84], [26, 84]]

private def w34p100tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98311,.leaf 304893008630736115890059273624792802235473,.leaf 304893008630736111054356355454246293050395,.leaf 24711492788715045866949140559386450311406564103747114031,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 4,.leaf 4,.leaf 6,.leaf 6,.leaf 4,.leaf 4],.leaf 8,.leaf 8],.split [.leaf 98313,.leaf 88133138265385211260233377384751897349147,.leaf 8,.leaf 8],.leaf 10425159155247006343062387324782655],.split [.leaf 98313,.leaf 10,.leaf 88133143417117097054197020754604577818651,.leaf 10],.leaf 1099511727131],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 12,.leaf 12,.split [.leaf 98311,.leaf 86011318807855599306275010456534579626989906306831291417,.leaf 2203670655318724937871554048797101629127268602905,.leaf 87112291306599265513266673822553960683015,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.split [.leaf 98311,.leaf 464227543050653193864285523,.leaf 5115255819471865951065129269999152790266395595803,.leaf 87112293821617896787855889485702514184271,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 12,.leaf 12,.leaf 6,.leaf 6],.leaf 8,.leaf 8],.leaf 18,.leaf 18],.leaf 20,.leaf 20]]

private theorem w34p100check : Rejected w34p100rules [w34p100r5,w34p100r1,w34p100r2,w34p100r3,w34p100r6,w34p100r0] :=
  certify _ _ w34p100tree (by decide +kernel)

theorem w34p100 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p100rules)
    (h5 : f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h2 : f 19 * D.d + (f 15 * D.e + (D.c * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 1 * D.e + (D.a * (1-D.a) + (-1))))) = 0)
    : False := by
  apply w34p100check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) (by decide) h5
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 15)) D.rep_md (hf 19)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0

end Letac.Wide
