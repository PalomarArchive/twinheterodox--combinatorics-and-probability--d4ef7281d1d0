module

public import Letac.ShiftProof
public import Letac.Mass34P139

@[expose] public section
noncomputable section
namespace Letac.Wide
open Grid Packed

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def w34p139s0 : Shift :=
  ⟨[46, 4], [],
    (free mc (free md (free ma (free mg [((Quad.plus mt (Quad.plus mb (Quad.opposite mI))),[])]))))⟩

def w34p139direct : Rules := [[101, 140],
    [85, 142],
    [98, 157],
    [6, 162],
    [6, 164],
    [4, 92],
    [18, 96],
    [24, 142],
    [11, 26],
    [10, 98],
    [12, 98],
    [46, 148],
    [100, 141],
    [84, 143],
    [99, 156],
    [24, 100],
    [10, 100],
    [12, 100],
    [34, 106],
    [34, 52],
    [40, 46],
    [40, 98],
    [40, 100]]

def w34p139atlas : Atlas :=
  ⟨[w34p139r8,w34p139r5,w34p139r1,w34p139r0,w34p139r7,w34p139r6,w34p139r3,w34p139r2,w34p139r4],w34p139direct,[],[w34p139s0]⟩

private def w34p139steps : List Step :=
  [.direct 0,
    .direct 1,
    .direct 2,
    .shift 0 [549755866113, 549755866152, 32769, 32808, 549755867661, 549755867697, 32781, 32817, 32771, 32808, 32772, 32808, 32781, 32817, 32781, 32817],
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
    .direct 21,
    .direct 22]

theorem w34p139ban (D : Vars) (f : ℕ → ℝ) (h : Valid D.base f w34p139atlas) :
    Ban (literal f) w34p139rules :=
  sweep_ok (st := w34p139steps) D.pos h (by decide +kernel)

theorem w34p139end (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (hd : Ban (literal f) w34p139direct)
    (hp : ∀ p ∈ [], Template f p)
    (hs : ∀ s ∈ [w34p139s0], Applies D.base f s)
    (h8 : f 82 * D.d + (f 81 * D.a + (f 79 * D.g + (f 78 * D.e + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1)))))) = 0)
    (h5 : f 48 * D.c + (f 46 * D.a + (f 45 * (1-D.c) + (f 43 * D.e + (f 42 * (1-D.a) + (D.d * D.g + (-1)))))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (D.a * (1-D.a) + (-1))))) = 0)
    (h7 : f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (D.c * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h4 : D.c * (1-D.a) + (D.d * D.e + (-1)) = 0)
    : False := by
  have ha : ∀ r ∈ [w34p139r8,w34p139r5,w34p139r1,w34p139r0,w34p139r7,w34p139r6,w34p139r3,w34p139r2,w34p139r4], Allowed D.base (literal f) r := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_meH (hf 78)) D.rep_mgH (hf 79)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h8
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_me (hf 43)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) D.rep_mc (hf 48)) (by decide) h5
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) (by decide) h7
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
    · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
    · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
    · exact finish ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) (by decide) h4
  exact w34p139 D f hf (w34p139ban D f ⟨ha,hd,hp,hs⟩) h4 h2 h3 h6 h7 h0 h1 h5 h8

end Letac.Wide
