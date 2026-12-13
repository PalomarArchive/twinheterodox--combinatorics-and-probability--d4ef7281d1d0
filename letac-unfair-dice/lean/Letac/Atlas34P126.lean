module

public import Letac.ShiftProof
public import Letac.Mass34P126

@[expose] public section
noncomputable section
namespace Letac.Wide
open Grid Packed

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def w34p126s0 : Shift :=
  ⟨[158, 18], [],
    (free mc (free md (free ma (free mg [((Quad.plus mt (Quad.plus mb (Quad.opposite mI))),[])]))))⟩

def w34p126direct : Rules := [[35, 58],
    [3, 62],
    [30, 91],
    [18, 92],
    [18, 96],
    [10, 98],
    [12, 98],
    [62, 162],
    [135, 164],
    [30, 134],
    [30, 136],
    [68, 98],
    [34, 59],
    [2, 63],
    [34, 162],
    [34, 134],
    [34, 136],
    [18, 40],
    [18, 106],
    [24, 98],
    [24, 30],
    [24, 34]]

def w34p126atlas : Atlas :=
  ⟨[w34p126r5,w34p126r0,w34p126r8,w34p126r7,w34p126r4,w34p126r2,w34p126r6,w34p126r1,w34p126r3],w34p126direct,[],[w34p126s0]⟩

private def w34p126steps : List Step :=
  [.direct 0,
    .direct 1,
    .direct 2,
    .shift 0 [549755865603, 549755865640, 32769, 32808, 549755867661, 549755867697, 32781, 32817, 32771, 32808, 32772, 32808, 32781, 32817, 32781, 32817],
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

theorem w34p126ban (D : Vars) (f : ℕ → ℝ) (h : Valid D.base f w34p126atlas) :
    Ban (literal f) w34p126rules :=
  sweep_ok (st := w34p126steps) D.pos h (by decide +kernel)

theorem w34p126end (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (hd : Ban (literal f) w34p126direct)
    (hp : ∀ p ∈ [], Template f p)
    (hs : ∀ s ∈ [w34p126s0], Applies D.base f s)
    (h5 : f 48 * D.c + (f 46 * D.a + (f 45 * (1-D.c) + (f 43 * D.e + (f 42 * (1-D.a) + (D.d * D.g + (-1)))))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (f 1 * D.e + (D.a * (1-D.a) + (-1)))))) = 0)
    (h8 : f 82 * D.d + (f 81 * D.a + (f 79 * D.g + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    (h7 : f 68 * D.d + (f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1))))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1)))) = 0)
    (h1 : f 12 * D.d + (f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h3 : D.d * D.e + (D.a * (1-D.c) + (-1)) = 0)
    : False := by
  have ha : ∀ r ∈ [w34p126r5,w34p126r0,w34p126r8,w34p126r7,w34p126r4,w34p126r2,w34p126r6,w34p126r1,w34p126r3], Allowed D.base (literal f) r := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_me (hf 43)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) D.rep_mc (hf 48)) (by decide) h5
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_mgH (hf 79)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h8
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h7
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
    · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h6
    · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_md (hf 12)) (by decide) h1
    · exact finish ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  exact w34p126 D f hf (w34p126ban D f ⟨ha,hd,hp,hs⟩) h3 h1 h6 h2 h4 h7 h8 h0 h5

end Letac.Wide
