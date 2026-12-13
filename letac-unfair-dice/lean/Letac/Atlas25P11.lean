module

public import Letac.ShiftProof
public import Letac.Mass25P11

@[expose] public section
noncomputable section
namespace Letac.Wide
open Grid Packed

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def w25p11s0 : Shift :=
  ⟨[62, 2], [],
    (free mc (free mg (free me (free mb [((Quad.plus mt (Quad.plus md (Quad.opposite mI))),[])]))))⟩

def w25p11direct : Rules := [[31, 104],
    [18, 40],
    [34, 122],
    [98, 104, 122],
    [18, 116, 122],
    [18, 108],
    [59, 132],
    [62, 122],
    [30, 105],
    [18, 46, 122],
    [2, 21],
    [12, 98],
    [36, 136],
    [58, 133],
    [20, 136],
    [40, 46],
    [20, 122],
    [20, 108],
    [3, 20]]

def w25p11atlas : Atlas :=
  ⟨[w25p11r0,w25p11r7,w25p11r2,w25p11r6,w25p11r5,w25p11r4,w25p11r1,w25p11r3],w25p11direct,[],[w25p11s0]⟩

private def w25p11steps : List Step :=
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
    .shift 0 [116244412438519706726891052565293474897249407328186435030263638920339145166404, 549755864074, 9223372870078481427, 549755864095, 9223372870078481445, 549755864113, 549755867185, 549755864131, 32781, 32781, 32799, 32799, 32817, 32817, 32835, 32835]]

theorem w25p11ban (D : Vars) (f : ℕ → ℝ) (h : Valid D.base f w25p11atlas) :
    Ban (literal f) w25p11rules :=
  sweep_ok (st := w25p11steps) D.pos h (by decide +kernel)

theorem w25p11end (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (hd : Ban (literal f) w25p11direct)
    (hp : ∀ p ∈ [], Template f p)
    (hs : ∀ s ∈ [w25p11s0], Applies D.base f s)
    (h0 : f 6 * D.c + (f 4 * (1-D.c) + (f 3 * D.g + (f 2 * D.e + (f 1 * D.d + (D.a * (1-D.a) + (-1)))))) = 0)
    (h7 : f 68 * D.a + (f 66 * D.g + (f 65 * D.e + (f 63 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    (h2 : f 20 * D.c + (f 18 * (1-D.c) + (f 17 * D.g + (f 15 * D.d + (D.a * D.e + (-1))))) = 0)
    (h6 : f 61 * D.a + (f 58 * D.e + (f 56 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h5 : f 54 * D.a + (f 52 * D.g + (f 49 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h4 : f 31 * D.g + (f 30 * D.e + (f 29 * D.d + (D.a * (1-D.c) + (-1)))) = 0)
    (h1 : f 10 * D.g + (f 9 * D.e + (D.c * (1-D.a) + (D.a * D.d + (-1)))) = 0)
    (h3 : f 23 * D.e + (D.c * D.d + (D.a * D.g + (-1))) = 0)
    : False := by
  have ha : ∀ r ∈ [w25p11r0,w25p11r7,w25p11r2,w25p11r6,w25p11r5,w25p11r4,w25p11r1,w25p11r3], Allowed D.base (literal f) r := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mdL (hf 1)) D.rep_meL (hf 2)) D.rep_mgL (hf 3)) D.rep_mtL (hf 4)) D.rep_mcL (hf 6)) (by decide) h0
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 63)) D.rep_meH (hf 65)) D.rep_mgH (hf 66)) D.rep_maH (hf 68)) (by decide) h7
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 15)) D.rep_mg (hf 17)) D.rep_mt (hf 18)) D.rep_mc (hf 20)) (by decide) h2
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 56)) D.rep_me (hf 58)) D.rep_ma (hf 61)) (by decide) h6
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 52)) D.rep_ma (hf 54)) (by decide) h5
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 29)) D.rep_me (hf 30)) D.rep_mg (hf 31)) (by decide) h4
    · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mad.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 9)) D.rep_mg (hf 10)) (by decide) h1
    · exact finish (addChoice ((D.rep_mcd.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 23)) (by decide) h3
  exact w25p11 D f hf (w25p11ban D f ⟨ha,hd,hp,hs⟩) h3 h1 h4 h5 h6 h2 h7 h0

end Letac.Wide
