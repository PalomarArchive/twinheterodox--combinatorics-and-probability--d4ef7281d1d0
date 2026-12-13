module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P161

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p153r3 : List Pick := (choose 26 md [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])])
def w34p153r5 : List Pick := (choose 43 me [((Quad.plus mcb (Quad.plus mdg (Quad.opposite mI))),[])])
def w34p153r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p153r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p153r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p153r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))

def w34p153rules : Rules := [[34, 52], [52, 58], [52, 62], [40, 98], [40, 100], [11, 40], [4, 35], [6, 106], [52, 86]]

private def w34p153tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 27670117777011705883,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.split [.leaf 98313,.leaf 6,.leaf 8,.leaf 6,.split [.leaf 10,.leaf 12,.leaf 10,.leaf 12,.leaf 23006662092745547302777160918234705922222891680929282017719196888256803945213720442381806757968552405505071,.leaf 12,.leaf 14,.leaf 12,.leaf 10,.leaf 12,.leaf 10,.leaf 12,.leaf 1099511730203,.leaf 12,.leaf 14,.leaf 12],.leaf 6,.leaf 8,.leaf 6],.leaf 2,.leaf 4,.leaf 2],.leaf 0],.leaf 16]]

private theorem w34p153check : Rejected w34p153rules [w34p153r3,w34p153r5,w34p153r2,w34p153r4,w34p153r6,w34p153r0] :=
  certify _ _ w34p153tree (by decide +kernel)

theorem w34p153 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p153rules)
    (h3 : f 26 * D.d + (D.c * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h5 : f 43 * D.e + (D.c * (1-D.a) + (D.d * D.g + (-1))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1))))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (D.a * (1-D.a) + (-1))))) = 0)
    : False := by
  apply w34p153check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 43)) (by decide) h5
  · exact finish (addChoice (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0

end Letac.Wide
