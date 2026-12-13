module

public import Letac.ShiftProof
public import Letac.Mass25P10

@[expose] public section
noncomputable section
namespace Letac.Wide
open Grid Packed

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def w25p10s0 : Shift :=
  ⟨[60, 2], [],
    (free mc (free mg (free me (free mb [((Quad.plus mt (Quad.plus md (Quad.opposite mI))),[])]))))⟩

def w25p10direct : Rules := [[45, 116],
    [20, 54],
    [20, 122],
    [46, 108],
    [108, 112, 116],
    [20, 104, 108],
    [59, 130],
    [60, 108],
    [44, 117],
    [58, 131],
    [18, 136],
    [34, 54],
    [18, 122],
    [18, 108],
    [3, 18],
    [12, 98],
    [20, 34, 108],
    [2, 19],
    [50, 136]]

def w25p10atlas : Atlas :=
  ⟨[w25p10r0,w25p10r7,w25p10r3,w25p10r6,w25p10r5,w25p10r4,w25p10r1,w25p10r2],w25p10direct,[],[w25p10s0]⟩

private def w25p10steps : List Step :=
  [.direct 0,
    .direct 1,
    .direct 2,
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
    .shift 0 [9223372870078481409, 549755864074, 9223372870078481427, 549755864095, 9223372870078481445, 549755864113, 549755867167, 549755864131, 32781, 32781, 32799, 32799, 32817, 32817, 32835, 32835],
    .direct 15,
    .direct 16,
    .direct 17,
    .direct 18]

theorem w25p10ban (D : Vars) (f : ℕ → ℝ) (h : Valid D.base f w25p10atlas) :
    Ban (literal f) w25p10rules :=
  sweep_ok (st := w25p10steps) D.pos h (by decide +kernel)

theorem w25p10end (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (hd : Ban (literal f) w25p10direct)
    (hp : ∀ p ∈ [], Template f p)
    (hs : ∀ s ∈ [w25p10s0], Applies D.base f s)
    (h0 : f 6 * D.c + (f 4 * (1-D.c) + (f 3 * D.g + (f 2 * D.e + (f 1 * D.d + (D.a * (1-D.a) + (-1)))))) = 0)
    (h7 : f 68 * D.a + (f 66 * D.g + (f 65 * D.e + (f 63 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    (h3 : f 27 * D.c + (f 25 * (1-D.c) + (f 23 * D.e + (f 22 * D.d + (D.a * D.g + (-1))))) = 0)
    (h6 : f 61 * D.a + (f 58 * D.e + (f 56 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h5 : f 54 * D.a + (f 52 * D.g + (f 49 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h4 : f 31 * D.g + (f 30 * D.e + (f 29 * D.d + (D.a * (1-D.c) + (-1)))) = 0)
    (h1 : f 10 * D.g + (f 9 * D.e + (D.c * (1-D.a) + (D.a * D.d + (-1)))) = 0)
    (h2 : f 17 * D.g + (D.c * D.d + (D.a * D.e + (-1))) = 0)
    : False := by
  have ha : ∀ r ∈ [w25p10r0,w25p10r7,w25p10r3,w25p10r6,w25p10r5,w25p10r4,w25p10r1,w25p10r2], Allowed D.base (literal f) r := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mdL (hf 1)) D.rep_meL (hf 2)) D.rep_mgL (hf 3)) D.rep_mtL (hf 4)) D.rep_mcL (hf 6)) (by decide) h0
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 63)) D.rep_meH (hf 65)) D.rep_mgH (hf 66)) D.rep_maH (hf 68)) (by decide) h7
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 22)) D.rep_me (hf 23)) D.rep_mt (hf 25)) D.rep_mc (hf 27)) (by decide) h3
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 56)) D.rep_me (hf 58)) D.rep_ma (hf 61)) (by decide) h6
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 52)) D.rep_ma (hf 54)) (by decide) h5
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 29)) D.rep_me (hf 30)) D.rep_mg (hf 31)) (by decide) h4
    · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mad.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 9)) D.rep_mg (hf 10)) (by decide) h1
    · exact finish (addChoice ((D.rep_mcd.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 17)) (by decide) h2
  exact w25p10 D f hf (w25p10ban D f ⟨ha,hd,hp,hs⟩) h2 h1 h4 h5 h6 h3 h7 h0

end Letac.Wide
