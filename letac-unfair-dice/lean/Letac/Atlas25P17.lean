module

public import Letac.ShiftProof
public import Letac.Mass25P17

@[expose] public section
noncomputable section
namespace Letac.Wide
open Grid Packed

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def w25p17s0 : Shift :=
  ⟨[62, 4], [],
    (free mc (free mg (free md (free mb [((Quad.plus mt (Quad.plus me (Quad.opposite mI))),[])]))))⟩

def w25p17direct : Rules := [[30, 94],
    [19, 90],
    [26, 30],
    [20, 122],
    [84, 90, 122],
    [30, 114, 122],
    [61, 132],
    [62, 122],
    [18, 91],
    [30, 44, 122],
    [4, 35],
    [12, 84],
    [22, 136],
    [26, 44],
    [34, 122],
    [34, 136],
    [34, 94],
    [60, 133],
    [5, 34]]

def w25p17atlas : Atlas :=
  ⟨[w25p17r0,w25p17r7,w25p17r1,w25p17r6,w25p17r5,w25p17r4,w25p17r2,w25p17r3],w25p17direct,[],[w25p17s0]⟩

private def w25p17steps : List Step :=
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
    .direct 15,
    .direct 16,
    .direct 17,
    .direct 18,
    .shift 0 [9223372870078481409, 549755864083, 9223372870078481418, 549755864095, 2606289788811758539323841324304443, 549755864122, 549755867194, 549755864131, 32790, 32790, 32799, 32799, 32826, 32826, 32835, 32835]]

theorem w25p17ban (D : Vars) (f : ℕ → ℝ) (h : Valid D.base f w25p17atlas) :
    Ban (literal f) w25p17rules :=
  sweep_ok (st := w25p17steps) D.pos h (by decide +kernel)

theorem w25p17end (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (hd : Ban (literal f) w25p17direct)
    (hp : ∀ p ∈ [], Template f p)
    (hs : ∀ s ∈ [w25p17s0], Applies D.base f s)
    (h0 : f 6 * D.c + (f 4 * (1-D.c) + (f 3 * D.g + (f 2 * D.e + (f 1 * D.d + (D.a * (1-D.a) + (-1)))))) = 0)
    (h7 : f 68 * D.a + (f 66 * D.g + (f 64 * D.d + (f 63 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    (h1 : f 13 * D.c + (f 11 * (1-D.c) + (f 10 * D.g + (f 9 * D.e + (D.a * D.d + (-1))))) = 0)
    (h6 : f 61 * D.a + (f 57 * D.d + (f 56 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h5 : f 47 * D.a + (f 45 * D.g + (f 42 * (1-D.a) + (D.c * D.d + (-1)))) = 0)
    (h4 : f 31 * D.g + (f 30 * D.e + (f 29 * D.d + (D.a * (1-D.c) + (-1)))) = 0)
    (h2 : f 17 * D.g + (f 15 * D.d + (D.c * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h3 : f 22 * D.d + (D.c * D.e + (D.a * D.g + (-1))) = 0)
    : False := by
  have ha : ∀ r ∈ [w25p17r0,w25p17r7,w25p17r1,w25p17r6,w25p17r5,w25p17r4,w25p17r2,w25p17r3], Allowed D.base (literal f) r := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mdL (hf 1)) D.rep_meL (hf 2)) D.rep_mgL (hf 3)) D.rep_mtL (hf 4)) D.rep_mcL (hf 6)) (by decide) h0
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 63)) D.rep_mdH (hf 64)) D.rep_mgH (hf 66)) D.rep_maH (hf 68)) (by decide) h7
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mad.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 9)) D.rep_mg (hf 10)) D.rep_mt (hf 11)) D.rep_mc (hf 13)) (by decide) h1
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 56)) D.rep_md (hf 57)) D.rep_ma (hf 61)) (by decide) h6
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mcd.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_mg (hf 45)) D.rep_ma (hf 47)) (by decide) h5
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 29)) D.rep_me (hf 30)) D.rep_mg (hf 31)) (by decide) h4
    · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 15)) D.rep_mg (hf 17)) (by decide) h2
    · exact finish (addChoice ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 22)) (by decide) h3
  exact w25p17 D f hf (w25p17ban D f ⟨ha,hd,hp,hs⟩) h3 h2 h4 h5 h6 h1 h7 h0

end Letac.Wide
