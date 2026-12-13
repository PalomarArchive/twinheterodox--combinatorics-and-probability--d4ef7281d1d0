module

public import Letac.ShiftProof
public import Letac.Mass25P22

@[expose] public section
noncomputable section
namespace Letac.Wide
open Grid Packed

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def w25p22s0 : Shift :=
  ⟨[58, 72], [],
    (free ma (free mt (free mg (free md [((Quad.plus me (Quad.plus mb (Quad.opposite mI))),[])]))))⟩

def w25p22direct : Rules := [[54, 62],
    [2, 75],
    [44, 117],
    [6, 122],
    [3, 74],
    [26, 72],
    [26, 44, 50],
    [20, 26, 62],
    [12, 58],
    [34, 54],
    [45, 116],
    [58, 131],
    [8, 136],
    [34, 122],
    [20, 122],
    [26, 58],
    [6, 12, 34],
    [12, 34, 62],
    [59, 130],
    [12, 20, 34],
    [26, 34, 62],
    [20, 26, 34]]

def w25p22atlas : Atlas :=
  ⟨[w25p22r7,w25p22r6,w25p22r0,w25p22r5,w25p22r3,w25p22r1,w25p22r4,w25p22r2],w25p22direct,[],[w25p22s0]⟩

private def w25p22steps : List Step :=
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
    .shift 0 [9223372870078481923, 9223372870078481932, 9223372870078481959, 9223372870078481969, 549755863553, 549755864607, 549755863592, 549755864643, 32790, 32799, 32826, 32835, 32790, 32799, 32826, 32835],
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

theorem w25p22ban (D : Vars) (f : ℕ → ℝ) (h : Valid D.base f w25p22atlas) :
    Ban (literal f) w25p22rules :=
  sweep_ok (st := w25p22steps) D.pos h (by decide +kernel)

theorem w25p22end (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (hd : Ban (literal f) w25p22direct)
    (hp : ∀ p ∈ [], Template f p)
    (hs : ∀ s ∈ [w25p22s0], Applies D.base f s)
    (h7 : f 68 * D.a + (f 66 * D.g + (f 65 * D.e + (f 64 * D.d + (f 63 * (1-D.a) + (D.c * (1-D.c) + (-1)))))) = 0)
    (h6 : f 61 * D.a + (f 58 * D.e + (f 57 * D.d + (f 56 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    (h0 : f 6 * D.c + (f 4 * (1-D.c) + (f 3 * D.g + (f 1 * D.d + (D.a * (1-D.a) + (-1))))) = 0)
    (h5 : f 38 * D.g + (f 37 * D.e + (f 36 * D.d + (D.c * (1-D.a) + (-1)))) = 0)
    (h3 : f 27 * D.c + (f 25 * (1-D.c) + (f 22 * D.d + (D.a * D.g + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 11 * (1-D.c) + (f 10 * D.g + (D.a * D.d + (-1)))) = 0)
    (h4 : f 31 * D.g + (f 29 * D.d + (D.c * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h2 : f 17 * D.g + (D.c * D.d + (D.a * D.e + (-1))) = 0)
    : False := by
  have ha : ∀ r ∈ [w25p22r7,w25p22r6,w25p22r0,w25p22r5,w25p22r3,w25p22r1,w25p22r4,w25p22r2], Allowed D.base (literal f) r := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 63)) D.rep_mdH (hf 64)) D.rep_meH (hf 65)) D.rep_mgH (hf 66)) D.rep_maH (hf 68)) (by decide) h7
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 56)) D.rep_md (hf 57)) D.rep_me (hf 58)) D.rep_ma (hf 61)) (by decide) h6
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mdL (hf 1)) D.rep_mgL (hf 3)) D.rep_mtL (hf 4)) D.rep_mcL (hf 6)) (by decide) h0
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 36)) D.rep_me (hf 37)) D.rep_mg (hf 38)) (by decide) h5
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 22)) D.rep_mt (hf 25)) D.rep_mc (hf 27)) (by decide) h3
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mad.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 10)) D.rep_mt (hf 11)) D.rep_mc (hf 13)) (by decide) h1
    · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 29)) D.rep_mg (hf 31)) (by decide) h4
    · exact finish (addChoice ((D.rep_mcd.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 17)) (by decide) h2
  exact w25p22 D f hf (w25p22ban D f ⟨ha,hd,hp,hs⟩) h2 h4 h1 h3 h5 h0 h6 h7

end Letac.Wide
