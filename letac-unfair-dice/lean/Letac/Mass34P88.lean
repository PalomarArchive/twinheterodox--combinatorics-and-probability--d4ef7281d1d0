module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P122

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p88r5 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])]
def w34p88r3 : List Pick := (choose 26 md [((Quad.plus mat (Quad.opposite mI)),[])])
def w34p88r2 : List Pick := (choose 20 mc (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])])))
def w34p88r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p88r7 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p88r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))
def w34p88r8 : List Pick := (choose 68 md (choose 67 ma (choose 65 mg (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])]))))

def w34p88rules : Rules := [[52, 58], [52, 62], [68, 98], [18, 106], [20, 106], [68, 126], [30, 134], [30, 136]]

private def w34p88tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.split [.leaf 98313,.leaf 4,.leaf 2928712439657212045741363663102636839628754292757,.leaf 4,.split [.leaf 98313,.leaf 6,.leaf 8,.leaf 6,.leaf 467854310637607282307863853,.leaf 6,.leaf 8,.leaf 6,.split [.leaf 98313,.leaf 10,.leaf 2936769395596308987168844016305782770416524199431337560956373780622538788198395582479,.leaf 10,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 6,.leaf 8,.leaf 6,.leaf 1099511731227,.leaf 6,.leaf 8,.leaf 6],.leaf 4,.leaf 309485028700436407469052021,.leaf 4],.leaf 0,.leaf 2,.leaf 0],.leaf 27670117227255924763,.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.leaf 5192297172855559823598185431010421,.leaf 0,.leaf 2,.leaf 0],.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.split [.leaf 98313,.leaf 4,.leaf 174564864736730082765077627959631767834669,.leaf 4,.leaf 87452573632955387187278130637996231331843,.leaf 4,.leaf 309485028700436407469052021,.leaf 4],.leaf 0,.leaf 2,.leaf 0],.leaf 1099511728245,.leaf 65617,.leaf 65653]]]

private theorem w34p88check : Rejected w34p88rules [w34p88r5,w34p88r3,w34p88r2,w34p88r4,w34p88r7,w34p88r1,w34p88r8] :=
  certify _ _ w34p88tree (by decide +kernel)

theorem w34p88 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p88rules)
    (h5 : D.c * (1-D.a) + (D.d * D.e + (-1)) = 0)
    (h3 : f 26 * D.d + (D.a * (1-D.c) + (-1)) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h7 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1))))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    (h8 : f 68 * D.d + (f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1))))) = 0)
    : False := by
  apply w34p88check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) (by decide) h5
  · exact finish (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h8

end Letac.Wide
