module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P101

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p122r1 : List Pick := (choose 12 md [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])])
def w34p122r2 : List Pick := (choose 19 md [((Quad.plus mce (Quad.plus mag (Quad.opposite mI))),[])])
def w34p122r3 : List Pick := (choose 26 md [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p122r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL [((Quad.plus mabL (Quad.opposite mIL)),[])])))
def w34p122r8 : List Pick := (choose 82 mdH (choose 81 maH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])])))
def w34p122r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])]))))
def w34p122r5 : List Pick := (choose 39 ma (choose 38 mt (choose 37 mg (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])]))))

def w34p122rules : Rules := [[6, 10, 52], [12, 154], [24, 58], [52, 60], [52, 62], [6, 162], [6, 24, 164], [38, 60], [12, 70], [59, 74], [61, 76]]

private def w34p122tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.split [.leaf 98311,.leaf 1649267542025,.leaf 773712543288339904812092425,.leaf 0,.split [.leaf 98307,.leaf 2,.leaf 1649267540993,.leaf 2,.leaf 12980742924885316070470243741405223,.leaf 2,.split [.leaf 98313,.leaf 4,.leaf 6,.leaf 4,.leaf 8,.leaf 4,.leaf 6,.leaf 4,.leaf 36779894487955033231893389568229102249025481763790590985,.leaf 4,.leaf 6,.leaf 4,.leaf 8,.leaf 4,.leaf 6,.leaf 4],.leaf 2],.leaf 18446745211875985417,.split [.leaf 98307,.leaf 2,.split [.leaf 98313,.leaf 4,.leaf 6,.leaf 4,.leaf 8,.leaf 4,.leaf 6,.leaf 4,.leaf 7808728161633426868443301961371657,.leaf 4,.leaf 6,.leaf 4,.leaf 8,.leaf 4,.leaf 6,.leaf 4],.leaf 2,.leaf 740454440885686391315974050768877208670473,.leaf 2,.leaf 310693954520051028053821711,.leaf 2],.leaf 0]],.split [.leaf 98313,.split [.leaf 98311,.split [.leaf 98307,.leaf 1649267541003,.leaf 10,.leaf 10,.leaf 5115256036912301029975802245619123802900325798231,.leaf 12,.leaf 10,.leaf 10],.leaf 464227542762422800532704559,.leaf 0,.split [.leaf 98307,.leaf 2,.leaf 1649267540993,.leaf 2,.leaf 134859612745708113960487481453167184153311380624130707521,.leaf 2,.split [.leaf 98313,.leaf 4,.leaf 14,.leaf 4,.leaf 8,.leaf 4,.leaf 14,.leaf 4,.split [.leaf 98313,.leaf 16,.leaf 18,.leaf 18,.leaf 20,.leaf 20,.leaf 18,.leaf 18,.leaf 1649267509275,.leaf 16,.leaf 18,.leaf 18,.leaf 20,.leaf 20,.leaf 18,.leaf 18],.leaf 4,.leaf 14,.leaf 4,.leaf 8,.leaf 4,.leaf 14,.leaf 4],.leaf 2],.leaf 65545,.split [.leaf 98307,.leaf 2,.split [.leaf 98313,.leaf 4,.leaf 14,.leaf 4,.leaf 8,.leaf 4,.leaf 14,.leaf 4,.leaf 1649267509275,.leaf 4,.leaf 14,.leaf 4,.leaf 8,.leaf 4,.leaf 14,.leaf 4],.leaf 2,.leaf 1649267508239,.leaf 2,.leaf 310693954520051028053821711,.leaf 2],.leaf 0]]]]

private theorem w34p122check : Rejected w34p122rules [w34p122r1,w34p122r2,w34p122r3,w34p122r0,w34p122r8,w34p122r4,w34p122r5] :=
  certify _ _ w34p122tree (by decide +kernel)

theorem w34p122 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p122rules)
    (h1 : f 12 * D.d + (D.c * (1-D.a) + (D.a * D.e + (-1))) = 0)
    (h2 : f 19 * D.d + (D.c * D.e + (D.a * D.g + (-1))) = 0)
    (h3 : f 26 * D.d + (D.c * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (D.a * (1-D.a) + (-1)))) = 0)
    (h8 : f 82 * D.d + (f 81 * D.a + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (f 29 * D.e + (D.d * (1-D.a) + (-1))))) = 0)
    (h5 : f 39 * D.a + (f 38 * (1-D.c) + (f 37 * D.g + (f 35 * (1-D.a) + (D.d * D.e + (-1))))) = 0)
    : False := by
  apply w34p122check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 12)) (by decide) h1
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 19)) (by decide) h2
  · exact finish (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h8
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mg (hf 37)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) (by decide) h5

end Letac.Wide
