module

public import Letac.ShiftProof
public import Letac.Mass34P159

@[expose] public section
noncomputable section
namespace Letac.Wide
open Grid Packed

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def w34p159s0 : Shift :=
  ⟨[140, 98], [],
    (free mc (free md (free ma (free mb [((Quad.plus mg (Quad.plus me (Quad.opposite mI))),[])]))))⟩

def w34p159direct : Rules := [[21, 60],
    [5, 62],
    [18, 77],
    [30, 78],
    [30, 82],
    [10, 98],
    [12, 98],
    [62, 162],
    [149, 164],
    [18, 148],
    [18, 150],
    [68, 98],
    [20, 61],
    [4, 63],
    [20, 162],
    [20, 148],
    [20, 150],
    [26, 30],
    [30, 106],
    [38, 98],
    [18, 38],
    [20, 38]]

def w34p159atlas : Atlas :=
  ⟨[w34p159r5,w34p159r0,w34p159r8,w34p159r7,w34p159r4,w34p159r1,w34p159r6,w34p159r2,w34p159r3],w34p159direct,[],[w34p159s0]⟩

private def w34p159steps : List Step :=
  [.direct 0,
    .direct 1,
    .direct 2,
    .shift 0 [43726286745489266025487713225400760980228, 155951439953660061532869178, 736459896718712798440672922182174069025824428602, 32826, 155951449177032628816138783, 155951439953660087302672963, 2616430994218051751913740845568570, 32835, 549755866134, 549755864086, 549755867706, 32826, 465436458998377697540919839, 18446744949882932931, 549755867679, 32835],
    .direct 3,
    .direct 4,
    .direct 5,
    .direct 6,
    .direct 7,
    .direct 8,
    .direct 9,
    .direct 10,
    .direct 11,
    .direct 12,
    .direct 13,
    .direct 14,
    .direct 15,
    .direct 16,
    .direct 17,
    .direct 18,
    .direct 19,
    .direct 20,
    .direct 21]

theorem w34p159ban (D : Vars) (f : ℕ → ℝ) (h : Valid D.base f w34p159atlas) :
    Ban (literal f) w34p159rules :=
  sweep_ok (st := w34p159steps) D.pos h (by decide +kernel)

theorem w34p159end (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (hd : Ban (literal f) w34p159direct)
    (hp : ∀ p ∈ [], Template f p)
    (hs : ∀ s ∈ [w34p159s0], Applies D.base f s)
    (h5 : f 41 * D.c + (f 39 * D.a + (f 38 * (1-D.c) + (f 37 * D.g + (f 35 * (1-D.a) + (D.d * D.e + (-1)))))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (f 1 * D.e + (D.a * (1-D.a) + (-1)))))) = 0)
    (h8 : f 82 * D.d + (f 81 * D.a + (f 78 * D.e + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (D.d * (1-D.a) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1)))) = 0)
    (h2 : f 19 * D.d + (f 15 * D.e + (D.c * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h3 : D.d * D.g + (D.a * (1-D.c) + (-1)) = 0)
    : False := by
  have ha : ∀ r ∈ [w34p159r5,w34p159r0,w34p159r8,w34p159r7,w34p159r4,w34p159r1,w34p159r6,w34p159r2,w34p159r3], Allowed D.base (literal f) r := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mg (hf 37)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) D.rep_mc (hf 41)) (by decide) h5
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_meH (hf 78)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h8
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
    · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h6
    · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 15)) D.rep_md (hf 19)) (by decide) h2
    · exact finish ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  exact w34p159 D f hf (w34p159ban D f ⟨ha,hd,hp,hs⟩) h3 h2 h6 h1 h4 h7 h8 h0 h5

end Letac.Wide
