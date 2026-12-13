module

public import Letac.ShiftProof
public import Letac.Mass34P114

@[expose] public section
noncomputable section
namespace Letac.Wide
open Grid Packed

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def w34p114s0 : Shift :=
  ⟨[34, 20], [],
    (free mc (free md (free ma (free mt [((Quad.plus mg (Quad.plus me (Quad.opposite mI))),[])]))))⟩

def w34p114direct : Rules := [[103, 126],
    [71, 130],
    [98, 159],
    [6, 162],
    [6, 164],
    [2, 78],
    [30, 82],
    [38, 130],
    [11, 40],
    [10, 98],
    [12, 98],
    [44, 134],
    [102, 127],
    [70, 131],
    [99, 158],
    [38, 102],
    [10, 102],
    [12, 102],
    [20, 106],
    [20, 52],
    [26, 44],
    [26, 98],
    [26, 102]]

def w34p114atlas : Atlas :=
  ⟨[w34p114r8,w34p114r4,w34p114r2,w34p114r0,w34p114r7,w34p114r6,w34p114r3,w34p114r1,w34p114r5],w34p114direct,[],[w34p114s0]⟩

private def w34p114steps : List Step :=
  [.direct 0,
    .direct 1,
    .direct 2,
    .shift 0 [231584187155735532629523814857665574241062128641812134031594712125668436529722, 155346977043852740503065146, 549755865622, 549755863574, 155346986267225305638851103, 155346977043852783452738115, 464831996088570374363632159, 549755863583, 549755867706, 32826, 9259401383629607482, 32826, 2616430994218051751913730108150330, 32835, 549755867679, 32835],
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

theorem w34p114ban (D : Vars) (f : ℕ → ℝ) (h : Valid D.base f w34p114atlas) :
    Ban (literal f) w34p114rules :=
  sweep_ok (st := w34p114steps) D.pos h (by decide +kernel)

theorem w34p114end (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (hd : Ban (literal f) w34p114direct)
    (hp : ∀ p ∈ [], Template f p)
    (hs : ∀ s ∈ [w34p114s0], Applies D.base f s)
    (h8 : f 82 * D.d + (f 81 * D.a + (f 79 * D.g + (f 78 * D.e + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1)))))) = 0)
    (h4 : f 41 * D.c + (f 39 * D.a + (f 38 * (1-D.c) + (f 37 * D.g + (f 35 * (1-D.a) + (D.d * D.e + (-1)))))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1))))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 1 * D.e + (D.a * (1-D.a) + (-1))))) = 0)
    (h7 : f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h5 : D.c * (1-D.a) + (D.d * D.g + (-1)) = 0)
    : False := by
  have ha : ∀ r ∈ [w34p114r8,w34p114r4,w34p114r2,w34p114r0,w34p114r7,w34p114r6,w34p114r3,w34p114r1,w34p114r5], Allowed D.base (literal f) r := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_meH (hf 78)) D.rep_mgH (hf 79)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h8
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mg (hf 37)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) D.rep_mc (hf 41)) (by decide) h4
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) (by decide) h7
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h6
    · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) D.rep_md (hf 26)) (by decide) h3
    · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
    · exact finish ((D.rep_mcb.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) (by decide) h5
  exact w34p114 D f hf (w34p114ban D f ⟨ha,hd,hp,hs⟩) h5 h1 h3 h6 h7 h0 h2 h4 h8

end Letac.Wide
