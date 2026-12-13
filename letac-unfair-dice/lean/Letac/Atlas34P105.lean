module

public import Letac.ShiftProof
public import Letac.Mass34P105

@[expose] public section
noncomputable section
namespace Letac.Wide
open Grid Packed

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def w34p105s0 : Shift :=
  ⟨[90, 20], [],
    (free mc (free md (free ma (free mt [((Quad.plus mg (Quad.plus mb (Quad.opposite mI))),[])]))))⟩

def w34p105direct : Rules := [[47, 114],
    [3, 116],
    [44, 159],
    [20, 162],
    [20, 164],
    [10, 70],
    [12, 84],
    [92, 116],
    [79, 96],
    [44, 78],
    [44, 82],
    [98, 122],
    [46, 115],
    [2, 117],
    [45, 158],
    [46, 92],
    [46, 78],
    [46, 82],
    [20, 52],
    [20, 106],
    [26, 98]]

def w34p105atlas : Atlas :=
  ⟨[w34p105r8,w34p105r0,w34p105r5,w34p105r4,w34p105r7,w34p105r3,w34p105r6,w34p105r1,w34p105r2],w34p105direct,[],[w34p105s0]⟩

private def w34p105steps : List Step :=
  [.direct 0,
    .direct 1,
    .direct 2,
    .shift 0 [7788445522333864571323653159947651, 549755863553, 32808, 32808, 549755865613, 549755863565, 32817, 32817, 549755867688, 32808, 32808, 32808, 549755867697, 32817, 32817, 32817],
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
    .shift 0 [549755864067, 549755864067, 32808, 32808, 549755864076, 549755864077, 32817, 32817, 549755867688, 32808, 32808, 32808, 549755867697, 32817, 32817, 32817],
    .direct 14,
    .direct 15,
    .direct 16,
    .direct 17,
    .direct 18,
    .direct 19,
    .direct 20]

theorem w34p105ban (D : Vars) (f : ℕ → ℝ) (h : Valid D.base f w34p105atlas) :
    Ban (literal f) w34p105rules :=
  sweep_ok (st := w34p105steps) D.pos h (by decide +kernel)

theorem w34p105end (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (hd : Ban (literal f) w34p105direct)
    (hp : ∀ p ∈ [], Template f p)
    (hs : ∀ s ∈ [w34p105s0], Applies D.base f s)
    (h8 : f 82 * D.d + (f 81 * D.a + (f 79 * D.g + (f 78 * D.e + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1)))))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (f 1 * D.e + (D.a * (1-D.a) + (-1)))))) = 0)
    (h5 : f 48 * D.c + (f 46 * D.a + (f 45 * (1-D.c) + (f 42 * (1-D.a) + (D.d * D.g + (-1))))) = 0)
    (h4 : f 41 * D.c + (f 39 * D.a + (f 38 * (1-D.c) + (f 35 * (1-D.a) + (D.d * D.e + (-1))))) = 0)
    (h7 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h2 : D.c * D.e + (D.a * D.g + (-1)) = 0)
    : False := by
  have ha : ∀ r ∈ [w34p105r8,w34p105r0,w34p105r5,w34p105r4,w34p105r7,w34p105r3,w34p105r6,w34p105r1,w34p105r2], Allowed D.base (literal f) r := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_meH (hf 78)) D.rep_mgH (hf 79)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h8
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) D.rep_mc (hf 48)) (by decide) h5
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) D.rep_mc (hf 41)) (by decide) h4
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h7
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
    · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h6
    · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
    · exact finish ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) (by decide) h2
  exact w34p105 D f hf (w34p105ban D f ⟨ha,hd,hp,hs⟩) h2 h1 h6 h3 h7 h4 h5 h0 h8

end Letac.Wide
