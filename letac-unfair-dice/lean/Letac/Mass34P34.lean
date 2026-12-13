module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P144

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p34r1 : List Pick := (choose 12 md [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])])
def w34p34r3 : List Pick := (choose 26 md [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p34r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 1 meL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))
def w34p34r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])]))))
def w34p34r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])]))))
def w34p34r5 : List Pick := (choose 39 ma (choose 38 mt (choose 37 mg (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])]))))

def w34p34rules : Rules := [[2, 35], [24, 58], [52, 60], [52, 62], [2, 38, 52], [3, 34], [38, 60], [2, 6, 24, 52], [2, 10, 24], [6, 10, 52], [12, 70], [52, 74], [61, 76], [30, 78], [24, 30, 38], [40, 74], [2, 24, 30, 52]]

private def w34p34tree : Tree :=
  .split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98311,.split [.leaf 0,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2,.leaf 1649267541001,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2],.leaf 7849293135583262501849967750089839,.leaf 0,.leaf 0,.leaf 8,.leaf 8,.leaf 0,.leaf 0,.leaf 65617,.leaf 65653,.leaf 0,.leaf 0,.leaf 8,.leaf 8],.split [.leaf 98313,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2,.leaf 1392682609047891326047227913,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2],.leaf 10,.leaf 10,.leaf 1649267509251,.leaf 5212579737201725628066154143648851,.leaf 10,.leaf 10,.leaf 1649267540999,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2,.leaf 1649267542023,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2],.leaf 10,.leaf 10,.split [.leaf 98313,.leaf 2,.leaf 12,.leaf 2,.leaf 6,.leaf 2,.leaf 12,.leaf 2,.leaf 1649267508323,.leaf 2,.leaf 12,.leaf 2,.leaf 6,.leaf 2,.leaf 12,.leaf 2],.leaf 1099511729269,.leaf 10,.leaf 10],.leaf 14,.leaf 464227542762422800532703535,.leaf 16,.leaf 18,.leaf 16,.split [.leaf 98313,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2,.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 20,.leaf 24,.leaf 24,.leaf 24,.leaf 24,.leaf 26,.leaf 20,.leaf 26,.leaf 20,.leaf 24,.leaf 24,.leaf 24,.leaf 24],.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2],.leaf 10,.leaf 10,.leaf 18173039321610489397237205807794179,.leaf 28,.leaf 10,.leaf 10,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2,.split [.leaf 98313,.leaf 20,.leaf 30,.leaf 20,.leaf 24,.leaf 24,.leaf 24,.leaf 24,.leaf 131008719134136556224543900653086033646631,.leaf 20,.leaf 30,.leaf 20,.leaf 24,.leaf 24,.leaf 24,.leaf 24],.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2],.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2,.split [.leaf 98313,.leaf 20,.leaf 30,.leaf 20,.leaf 24,.leaf 24,.leaf 24,.leaf 24,.leaf 26,.leaf 20,.leaf 26,.leaf 20,.leaf 24,.leaf 24,.leaf 24,.leaf 24],.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2],.leaf 10,.leaf 10,.leaf 5232861987227168893186800795879525,.leaf 28,.leaf 10,.leaf 10],.split [.leaf 0,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2,.leaf 1649267541001,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2],.leaf 32,.leaf 0,.leaf 0,.leaf 8,.leaf 8,.leaf 0,.leaf 0,.leaf 65617,.leaf 65653,.leaf 0,.leaf 0,.leaf 8,.leaf 8],.leaf 65545,.leaf 14,.split [.leaf 98313,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2,.leaf 7808728161633426796386193254713353,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2],.leaf 10,.leaf 10,.leaf 1649267509251,.leaf 28,.leaf 10,.leaf 10,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2,.leaf 1649267509275,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2],.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2,.leaf 1649267509275,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2],.leaf 10,.leaf 10,.split [.leaf 98313,.leaf 2,.leaf 12,.leaf 2,.leaf 6,.leaf 2,.leaf 12,.leaf 2,.leaf 1649267508323,.leaf 2,.leaf 12,.leaf 2,.leaf 6,.leaf 2,.leaf 12,.leaf 2],.leaf 28,.leaf 10,.leaf 10],.leaf 16,.leaf 18,.leaf 16]]]

private theorem w34p34check : Rejected w34p34rules [w34p34r1,w34p34r3,w34p34r0,w34p34r2,w34p34r4,w34p34r5] :=
  certify _ _ w34p34tree (by decide +kernel)

theorem w34p34 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p34rules)
    (h1 : f 12 * D.d + (D.c * (1-D.a) + (D.a * D.e + (-1))) = 0)
    (h3 : f 26 * D.d + (D.c * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 1 * D.e + (D.a * (1-D.a) + (-1))))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1))))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (f 29 * D.e + (D.d * (1-D.a) + (-1))))) = 0)
    (h5 : f 39 * D.a + (f 38 * (1-D.c) + (f 37 * D.g + (f 35 * (1-D.a) + (D.d * D.e + (-1))))) = 0)
    : False := by
  apply w34p34check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 12)) (by decide) h1
  · exact finish (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mg (hf 37)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) (by decide) h5

end Letac.Wide
