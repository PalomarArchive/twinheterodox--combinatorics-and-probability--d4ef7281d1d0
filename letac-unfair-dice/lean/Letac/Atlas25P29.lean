module

public import Letac.ShiftProof
public import Letac.Mass25P29

@[expose] public section
noncomputable section
namespace Letac.Wide
open Grid Packed

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def w25p29s0 : Shift :=
  ⟨[60, 74], [],
    (free ma (free mt (free me (free md [((Quad.plus mg (Quad.plus mb (Quad.opposite mI))),[])]))))⟩

def w25p29direct : Rules := [[4, 77],
    [18, 91],
    [2, 94],
    [5, 76],
    [40, 74],
    [18, 22, 40],
    [26, 58],
    [40, 44, 58],
    [30, 40, 44],
    [2, 12, 44],
    [61, 132],
    [8, 136],
    [19, 90],
    [44, 94],
    [12, 44, 58],
    [12, 30, 44],
    [26, 44],
    [12, 60],
    [40, 60],
    [60, 133],
    [30, 94]]

def w25p29atlas : Atlas :=
  ⟨[w25p29r7,w25p29r6,w25p29r0,w25p29r5,w25p29r2,w25p29r1,w25p29r4,w25p29r3],w25p29direct,[],[w25p29s0]⟩

private def w25p29steps : List Step :=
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
    .direct 19,
    .shift 0 [9223372870078481923, 9223372870078481932, 9223372870078481941, 9223372870078481951, 549755863553, 549755864625, 549755863574, 549755864643, 32808, 32817, 32826, 32835, 32808, 32817, 32826, 32835],
    .direct 20]

theorem w25p29ban (D : Vars) (f : ℕ → ℝ) (h : Valid D.base f w25p29atlas) :
    Ban (literal f) w25p29rules :=
  sweep_ok (st := w25p29steps) D.pos h (by decide +kernel)

theorem w25p29end (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (hd : Ban (literal f) w25p29direct)
    (hp : ∀ p ∈ [], Template f p)
    (hs : ∀ s ∈ [w25p29s0], Applies D.base f s)
    (h7 : f 68 * D.a + (f 66 * D.g + (f 65 * D.e + (f 64 * D.d + (f 63 * (1-D.a) + (D.c * (1-D.c) + (-1)))))) = 0)
    (h6 : f 47 * D.a + (f 45 * D.g + (f 44 * D.e + (f 42 * (1-D.a) + (D.c * D.d + (-1))))) = 0)
    (h0 : f 6 * D.c + (f 4 * (1-D.c) + (f 2 * D.e + (f 1 * D.d + (D.a * (1-D.a) + (-1))))) = 0)
    (h5 : f 38 * D.g + (f 37 * D.e + (f 36 * D.d + (D.c * (1-D.a) + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 18 * (1-D.c) + (f 15 * D.d + (D.a * D.e + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 11 * (1-D.c) + (f 9 * D.e + (D.a * D.d + (-1)))) = 0)
    (h4 : f 30 * D.e + (f 29 * D.d + (D.c * D.g + (D.a * (1-D.c) + (-1)))) = 0)
    (h3 : f 22 * D.d + (D.c * D.e + (D.a * D.g + (-1))) = 0)
    : False := by
  have ha : ∀ r ∈ [w25p29r7,w25p29r6,w25p29r0,w25p29r5,w25p29r2,w25p29r1,w25p29r4,w25p29r3], Allowed D.base (literal f) r := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 63)) D.rep_mdH (hf 64)) D.rep_meH (hf 65)) D.rep_mgH (hf 66)) D.rep_maH (hf 68)) (by decide) h7
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcd.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_me (hf 44)) D.rep_mg (hf 45)) D.rep_ma (hf 47)) (by decide) h6
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mdL (hf 1)) D.rep_meL (hf 2)) D.rep_mtL (hf 4)) D.rep_mcL (hf 6)) (by decide) h0
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 36)) D.rep_me (hf 37)) D.rep_mg (hf 38)) (by decide) h5
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 15)) D.rep_mt (hf 18)) D.rep_mc (hf 20)) (by decide) h2
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mad.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 9)) D.rep_mt (hf 11)) D.rep_mc (hf 13)) (by decide) h1
    · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 29)) D.rep_me (hf 30)) (by decide) h4
    · exact finish (addChoice ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 22)) (by decide) h3
  exact w25p29 D f hf (w25p29ban D f ⟨ha,hd,hp,hs⟩) h3 h4 h1 h2 h5 h0 h6 h7

end Letac.Wide
