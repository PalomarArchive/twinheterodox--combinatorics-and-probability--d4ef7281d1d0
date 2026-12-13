module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P143

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p147r2 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.plus mag (Quad.opposite mI)))),[])]
def w34p147r3 : List Pick := (choose 26 md [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])])
def w34p147r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p147r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p147r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))
def w34p147r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))

def w34p147rules : Rules := [[52, 58], [52, 62], [68, 98], [52, 100], [4, 106], [6, 106], [18, 106], [5, 20], [11, 26]]

private def w34p147tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.split [.leaf 98313,.leaf 4,.leaf 6,.leaf 6,.split [.leaf 98311,.leaf 8,.leaf 10,.leaf 8,.leaf 49143544409795297215109476973962698781258278774855938573580856210362830774689401638106599471,.leaf 8,.leaf 10,.leaf 8,.split [.leaf 98313,.leaf 12,.leaf 14,.leaf 14,.leaf 289932553196240050976205810123409887326909025974145113244091315169709554570269,.leaf 12,.leaf 14,.leaf 14,.leaf 16,.leaf 16,.leaf 14,.leaf 14,.leaf 16,.leaf 16,.leaf 14,.leaf 14],.leaf 8,.leaf 10,.leaf 8,.leaf 1099511728155,.leaf 8,.leaf 10,.leaf 8],.leaf 4,.leaf 6,.leaf 6],.leaf 0,.leaf 2,.leaf 0]]]

private theorem w34p147check : Rejected w34p147rules [w34p147r2,w34p147r3,w34p147r4,w34p147r6,w34p147r0,w34p147r1] :=
  certify _ _ w34p147tree (by decide +kernel)

theorem w34p147 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p147rules)
    (h2 : D.c * (1-D.a) + (D.d * D.e + (D.a * D.g + (-1))) = 0)
    (h3 : f 26 * D.d + (D.c * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1))))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (D.a * (1-D.a) + (-1))))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    : False := by
  apply w34p147check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mde.add (D.rep_mag.add D.rep_mI.neg))).init (f := literal f)) (by decide) h2
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1

end Letac.Wide
