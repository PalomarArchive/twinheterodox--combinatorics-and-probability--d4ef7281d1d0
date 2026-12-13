module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis25P25

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p35r1 : List Pick := (choose 12 md (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p35r6 : List Pick := (choose 46 ma (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])]))
def w34p35r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p35r8 : List Pick := (choose 75 md (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))
def w34p35r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])]))))
def w34p35r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])]))))

def w34p35rules : Rules := [[18, 148], [18, 150], [18, 59], [38, 60], [68, 84], [18, 30, 38], [34, 38, 62], [25, 40], [18, 44, 52], [46, 52, 60], [52, 62], [30, 68], [34, 38, 52], [18, 92], [24, 84], [44, 92], [46, 92], [24, 41], [19, 58], [60, 148], [30, 92], [60, 150], [24, 140, 150], [18, 24]]

private def w34p35tree : Tree :=
  .split [.leaf 98313,.split [.leaf 1649267508305,.split [.leaf 98313,.split [.leaf 98313,.leaf 2203670568546721109361061253568367258142976839267,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 27670117777011706925,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117777011705865,.leaf 1649267541001,.leaf 464227533827281157009543173,.split [.leaf 4,.leaf 159571100390622778847054161403437126353315300418183632649,.leaf 4,.leaf 6,.leaf 4,.leaf 1920252377885478672451511658478920906777182906316659085023729534047921932996005547323890423254094893,.leaf 4,.leaf 6,.leaf 4,.leaf 8,.leaf 4,.leaf 6,.leaf 4,.leaf 8,.leaf 4,.leaf 6],.leaf 10,.split [.leaf 4,.leaf 58718766105229932693319906644540455584400636773942922250181580517676643,.leaf 4,.leaf 6,.leaf 4,.leaf 12,.leaf 4,.leaf 6,.leaf 4,.leaf 8,.leaf 4,.leaf 6,.leaf 4,.leaf 8,.leaf 4,.leaf 6],.leaf 10,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 27670117777011706377,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 16,.split [.leaf 98313,.split [.leaf 98313,.leaf 24210032725772458929906182329885890099582221951182347351549060206236297,.leaf 1649267541001,.split [.leaf 4,.leaf 1920252459621551085445242546119498984353210253012426444049123393641346560947966893865248329417528421,.leaf 4,.leaf 18,.leaf 4,.leaf 20,.leaf 4,.leaf 20,.leaf 4,.leaf 22,.leaf 4,.leaf 22,.leaf 4,.leaf 22,.leaf 4,.leaf 22],.leaf 1649267509329,.leaf 10,.leaf 24,.leaf 10,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 16],.leaf 26,.leaf 26],.split [.leaf 1649267508251,.leaf 28,.split [.leaf 98313,.leaf 30,.leaf 32,.leaf 30,.split [.leaf 98313,.leaf 27670117777011706925,.split [.leaf 34,.leaf 34,.leaf 34,.leaf 34,.leaf 34,.leaf 34,.leaf 34,.leaf 34,.split [.leaf 98313,.leaf 36,.leaf 38,.leaf 36,.leaf 20,.leaf 36,.leaf 20,.leaf 36,.leaf 27670117811371447341,.leaf 36,.leaf 38,.leaf 36,.leaf 20,.leaf 36,.leaf 20,.leaf 36],.leaf 40,.leaf 65617,.leaf 40,.leaf 1472919751582681565993400871258328169866032419335,.leaf 40,.leaf 24,.leaf 40],.leaf 65617,.split [.leaf 34,.leaf 34,.leaf 34,.leaf 34,.leaf 34,.leaf 34,.leaf 34,.leaf 34,.split [.leaf 98313,.leaf 36,.leaf 42,.leaf 36,.leaf 20,.leaf 36,.leaf 20,.leaf 36,.leaf 27670117811371447341,.leaf 36,.leaf 42,.leaf 36,.leaf 20,.leaf 36,.leaf 20,.leaf 36],.leaf 40,.leaf 65617,.leaf 40,.leaf 1099511727113,.leaf 40,.leaf 24,.leaf 40],.leaf 44,.leaf 1099511727185,.leaf 44],.leaf 30,.leaf 32,.leaf 30],.leaf 28],.leaf 46]

private theorem w34p35check : Rejected w34p35rules [w34p35r1,w34p35r6,w34p35r3,w34p35r8,w34p35r2,w34p35r4] :=
  certify _ _ w34p35tree (by decide +kernel)

theorem w34p35 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p35rules)
    (h1 : f 12 * D.d + (f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h6 : f 46 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h8 : f 75 * D.d + (f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1))))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (f 29 * D.e + (D.d * (1-D.a) + (-1))))) = 0)
    : False := by
  apply w34p35check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_md (hf 12)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) D.rep_ma (hf 46)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h8
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4

end Letac.Wide
