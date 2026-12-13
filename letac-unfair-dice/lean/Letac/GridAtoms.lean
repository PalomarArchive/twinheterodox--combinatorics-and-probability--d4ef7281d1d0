module

public import Letac.GridTree

@[expose] public section
noncomputable section
namespace Letac.Grid

private theorem changeValue {v : ℕ → ℝ} {m : ℕ} {z : ℤ} {r t : ℝ}
    (h : Packed.Enc v m z r) (e : r = t) : Packed.Enc v m z t := e ▸ h

def mI : Quad := ⟨word .all .all false false,word .pos .all false false,word .all .pos false false,word .pos .pos false false⟩

theorem Vars.rep_mI (D : Vars) : Rep D.base D.a D.c 64 mI (1) := by
  unfold mI
  constructor
  · have h := D.word_ok .all .all false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pos .all false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .all .pos false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pos .pos false false
    apply changeValue h
    simp [Sq.value]; ring

def ma : Quad := ⟨word .pos .all false false,word .pp .all false false,word .pos .pos false false,word .pp .pos false false⟩

theorem Vars.rep_ma (D : Vars) : Rep D.base D.a D.c 64 ma (D.a) := by
  unfold ma
  constructor
  · have h := D.word_ok .pos .all false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pp .all false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pos .pos false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pp .pos false false
    apply changeValue h
    simp [Sq.value]; ring

def mc : Quad := ⟨word .all .pos false false,word .pos .pos false false,word .all .pp false false,word .pos .pp false false⟩

theorem Vars.rep_mc (D : Vars) : Rep D.base D.a D.c 64 mc (D.c) := by
  unfold mc
  constructor
  · have h := D.word_ok .all .pos false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pos .pos false false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .all .pp false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pos .pp false false
    apply changeValue h
    simp [Sq.value]; ring

def mb : Quad := ⟨word .neg .all false false,word .pn .all false false,word .neg .pos false false,word .pn .pos false false⟩

theorem Vars.rep_mb (D : Vars) : Rep D.base D.a D.c 64 mb ((1-D.a)) := by
  unfold mb
  constructor
  · have h := D.word_ok .neg .all false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pn .all false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .neg .pos false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pn .pos false false
    apply changeValue h
    simp [Sq.value]; ring

def mt : Quad := ⟨word .all .neg false false,word .pos .neg false false,word .all .pn false false,word .pos .pn false false⟩

theorem Vars.rep_mt (D : Vars) : Rep D.base D.a D.c 64 mt ((1-D.c)) := by
  unfold mt
  constructor
  · have h := D.word_ok .all .neg false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pos .neg false false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .all .pn false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pos .pn false false
    apply changeValue h
    simp [Sq.value]; ring

def md : Quad := ⟨word .all .all true false,word .pos .all true false,word .all .pos true false,word .pos .pos true false⟩

theorem Vars.rep_md (D : Vars) : Rep D.base D.a D.c 64 md (D.d) := by
  unfold md
  constructor
  · have h := D.word_ok .all .all true false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pos .all true false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .all .pos true false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pos .pos true false
    apply changeValue h
    simp [Sq.value]; ring

def me : Quad := ⟨word .all .all false true,word .pos .all false true,word .all .pos false true,word .pos .pos false true⟩

theorem Vars.rep_me (D : Vars) : Rep D.base D.a D.c 64 me (D.e) := by
  unfold me
  constructor
  · have h := D.word_ok .all .all false true
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pos .all false true
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .all .pos false true
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pos .pos false true
    apply changeValue h
    simp [Sq.value]; ring

def mat : Quad := ⟨word .pos .neg false false,word .pp .neg false false,word .pos .pn false false,word .pp .pn false false⟩

theorem Vars.rep_mat (D : Vars) : Rep D.base D.a D.c 64 mat (D.a * (1-D.c)) := by
  unfold mat
  constructor
  · have h := D.word_ok .pos .neg false false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pp .neg false false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pos .pn false false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pp .pn false false
    apply changeValue h
    simp [Sq.value]; ring

def mcd : Quad := ⟨word .all .pos true false,word .pos .pos true false,word .all .pp true false,word .pos .pp true false⟩

theorem Vars.rep_mcd (D : Vars) : Rep D.base D.a D.c 64 mcd (D.c * D.d) := by
  unfold mcd
  constructor
  · have h := D.word_ok .all .pos true false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pos .pos true false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .all .pp true false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pos .pp true false
    apply changeValue h
    simp [Sq.value]; ring

def mce : Quad := ⟨word .all .pos false true,word .pos .pos false true,word .all .pp false true,word .pos .pp false true⟩

theorem Vars.rep_mce (D : Vars) : Rep D.base D.a D.c 64 mce (D.c * D.e) := by
  unfold mce
  constructor
  · have h := D.word_ok .all .pos false true
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pos .pos false true
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .all .pp false true
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pos .pp false true
    apply changeValue h
    simp [Sq.value]; ring

def mae : Quad := ⟨word .pos .all false true,word .pp .all false true,word .pos .pos false true,word .pp .pos false true⟩

theorem Vars.rep_mae (D : Vars) : Rep D.base D.a D.c 64 mae (D.a * D.e) := by
  unfold mae
  constructor
  · have h := D.word_ok .pos .all false true
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pp .all false true
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pos .pos false true
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pp .pos false true
    apply changeValue h
    simp [Sq.value]; ring

def mad : Quad := ⟨word .pos .all true false,word .pp .all true false,word .pos .pos true false,word .pp .pos true false⟩

theorem Vars.rep_mad (D : Vars) : Rep D.base D.a D.c 64 mad (D.a * D.d) := by
  unfold mad
  constructor
  · have h := D.word_ok .pos .all true false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pp .all true false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pos .pos true false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pp .pos true false
    apply changeValue h
    simp [Sq.value]; ring

def mcb : Quad := ⟨word .neg .pos false false,word .pn .pos false false,word .neg .pp false false,word .pn .pp false false⟩

theorem Vars.rep_mcb (D : Vars) : Rep D.base D.a D.c 64 mcb (D.c * (1-D.a)) := by
  unfold mcb
  constructor
  · have h := D.word_ok .neg .pos false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pn .pos false false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .neg .pp false false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pn .pp false false
    apply changeValue h
    simp [Sq.value]; ring

def mdb : Quad := ⟨word .neg .all true false,word .pn .all true false,word .neg .pos true false,word .pn .pos true false⟩

theorem Vars.rep_mdb (D : Vars) : Rep D.base D.a D.c 64 mdb (D.d * (1-D.a)) := by
  unfold mdb
  constructor
  · have h := D.word_ok .neg .all true false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pn .all true false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .neg .pos true false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pn .pos true false
    apply changeValue h
    simp [Sq.value]; ring

def mdt : Quad := ⟨word .all .neg true false,word .pos .neg true false,word .all .pn true false,word .pos .pn true false⟩

theorem Vars.rep_mdt (D : Vars) : Rep D.base D.a D.c 64 mdt (D.d * (1-D.c)) := by
  unfold mdt
  constructor
  · have h := D.word_ok .all .neg true false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pos .neg true false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .all .pn true false
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pos .pn true false
    apply changeValue h
    simp [Sq.value]; ring

def mde : Quad := ⟨word .all .all true true,word .pos .all true true,word .all .pos true true,word .pos .pos true true⟩

theorem Vars.rep_mde (D : Vars) : Rep D.base D.a D.c 64 mde (D.d * D.e) := by
  unfold mde
  constructor
  · have h := D.word_ok .all .all true true
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pos .all true true
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .all .pos true true
    apply changeValue h
    simp [Sq.value]; ring
  · have h := D.word_ok .pos .pos true true
    apply changeValue h
    simp [Sq.value]; ring

def mIL : Quad := ⟨word .all .all false false,0,word .all .pos false false,0⟩

theorem Vars.rep_mIL (D : Vars) : Rep D.base 0 D.c 64 mIL (1) := by
  unfold mIL
  constructor
  · have h := D.word_ok .all .all false false
    apply changeValue h
    simp [Sq.value]
  · simp;exact Packed.Enc.zero ..
  · have h := D.word_ok .all .pos false false
    apply changeValue h
    simp [Sq.value]
  · simp;exact Packed.Enc.zero ..

def maL : Quad := ⟨word .pos .all false false,0,word .pos .pos false false,0⟩

theorem Vars.rep_maL (D : Vars) : Rep D.base 0 D.c 64 maL (D.a) := by
  unfold maL
  constructor
  · have h := D.word_ok .pos .all false false
    apply changeValue h
    simp [Sq.value]
  · simp;exact Packed.Enc.zero ..
  · have h := D.word_ok .pos .pos false false
    apply changeValue h
    simp [Sq.value]
  · simp;exact Packed.Enc.zero ..

def mcL : Quad := ⟨word .all .pos false false,0,word .all .pp false false,0⟩

theorem Vars.rep_mcL (D : Vars) : Rep D.base 0 D.c 64 mcL (D.c) := by
  unfold mcL
  constructor
  · have h := D.word_ok .all .pos false false
    apply changeValue h
    simp [Sq.value]
  · simp;exact Packed.Enc.zero ..
  · have h := D.word_ok .all .pp false false
    apply changeValue h
    simp [Sq.value]
  · simp;exact Packed.Enc.zero ..

def mbL : Quad := ⟨word .neg .all false false,0,word .neg .pos false false,0⟩

theorem Vars.rep_mbL (D : Vars) : Rep D.base 0 D.c 64 mbL ((1-D.a)) := by
  unfold mbL
  constructor
  · have h := D.word_ok .neg .all false false
    apply changeValue h
    simp [Sq.value]
  · simp;exact Packed.Enc.zero ..
  · have h := D.word_ok .neg .pos false false
    apply changeValue h
    simp [Sq.value]
  · simp;exact Packed.Enc.zero ..

def mtL : Quad := ⟨word .all .neg false false,0,word .all .pn false false,0⟩

theorem Vars.rep_mtL (D : Vars) : Rep D.base 0 D.c 64 mtL ((1-D.c)) := by
  unfold mtL
  constructor
  · have h := D.word_ok .all .neg false false
    apply changeValue h
    simp [Sq.value]
  · simp;exact Packed.Enc.zero ..
  · have h := D.word_ok .all .pn false false
    apply changeValue h
    simp [Sq.value]
  · simp;exact Packed.Enc.zero ..

def mdL : Quad := ⟨word .all .all true false,0,word .all .pos true false,0⟩

theorem Vars.rep_mdL (D : Vars) : Rep D.base 0 D.c 64 mdL (D.d) := by
  unfold mdL
  constructor
  · have h := D.word_ok .all .all true false
    apply changeValue h
    simp [Sq.value]
  · simp;exact Packed.Enc.zero ..
  · have h := D.word_ok .all .pos true false
    apply changeValue h
    simp [Sq.value]; ring
  · simp;exact Packed.Enc.zero ..

def meL : Quad := ⟨word .all .all false true,0,word .all .pos false true,0⟩

theorem Vars.rep_meL (D : Vars) : Rep D.base 0 D.c 64 meL (D.e) := by
  unfold meL
  constructor
  · have h := D.word_ok .all .all false true
    apply changeValue h
    simp [Sq.value]
  · simp;exact Packed.Enc.zero ..
  · have h := D.word_ok .all .pos false true
    apply changeValue h
    simp [Sq.value]; ring
  · simp;exact Packed.Enc.zero ..

def mabL : Quad := ⟨word .pn .all false false,0,word .pn .pos false false,0⟩

theorem Vars.rep_mabL (D : Vars) : Rep D.base 0 D.c 64 mabL (D.a * (1-D.a)) := by
  unfold mabL
  constructor
  · have h := D.word_ok .pn .all false false
    apply changeValue h
    simp [Sq.value]
  · simp;exact Packed.Enc.zero ..
  · have h := D.word_ok .pn .pos false false
    apply changeValue h
    simp [Sq.value]
  · simp;exact Packed.Enc.zero ..

def mIH : Quad := ⟨word .all .all false false,word .pos .all false false,0,0⟩

theorem Vars.rep_mIH (D : Vars) : Rep D.base D.a 0 64 mIH (1) := by
  unfold mIH
  constructor
  · have h := D.word_ok .all .all false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pos .all false false
    apply changeValue h
    simp [Sq.value]
  · simp;exact Packed.Enc.zero ..
  · simp;exact Packed.Enc.zero ..

def maH : Quad := ⟨word .pos .all false false,word .pp .all false false,0,0⟩

theorem Vars.rep_maH (D : Vars) : Rep D.base D.a 0 64 maH (D.a) := by
  unfold maH
  constructor
  · have h := D.word_ok .pos .all false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pp .all false false
    apply changeValue h
    simp [Sq.value]
  · simp;exact Packed.Enc.zero ..
  · simp;exact Packed.Enc.zero ..

def mcH : Quad := ⟨word .all .pos false false,word .pos .pos false false,0,0⟩

theorem Vars.rep_mcH (D : Vars) : Rep D.base D.a 0 64 mcH (D.c) := by
  unfold mcH
  constructor
  · have h := D.word_ok .all .pos false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pos .pos false false
    apply changeValue h
    simp [Sq.value]; ring
  · simp;exact Packed.Enc.zero ..
  · simp;exact Packed.Enc.zero ..

def mbH : Quad := ⟨word .neg .all false false,word .pn .all false false,0,0⟩

theorem Vars.rep_mbH (D : Vars) : Rep D.base D.a 0 64 mbH ((1-D.a)) := by
  unfold mbH
  constructor
  · have h := D.word_ok .neg .all false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pn .all false false
    apply changeValue h
    simp [Sq.value]
  · simp;exact Packed.Enc.zero ..
  · simp;exact Packed.Enc.zero ..

def mtH : Quad := ⟨word .all .neg false false,word .pos .neg false false,0,0⟩

theorem Vars.rep_mtH (D : Vars) : Rep D.base D.a 0 64 mtH ((1-D.c)) := by
  unfold mtH
  constructor
  · have h := D.word_ok .all .neg false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pos .neg false false
    apply changeValue h
    simp [Sq.value]; ring
  · simp;exact Packed.Enc.zero ..
  · simp;exact Packed.Enc.zero ..

def mdH : Quad := ⟨word .all .all true false,word .pos .all true false,0,0⟩

theorem Vars.rep_mdH (D : Vars) : Rep D.base D.a 0 64 mdH (D.d) := by
  unfold mdH
  constructor
  · have h := D.word_ok .all .all true false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pos .all true false
    apply changeValue h
    simp [Sq.value]; ring
  · simp;exact Packed.Enc.zero ..
  · simp;exact Packed.Enc.zero ..

def meH : Quad := ⟨word .all .all false true,word .pos .all false true,0,0⟩

theorem Vars.rep_meH (D : Vars) : Rep D.base D.a 0 64 meH (D.e) := by
  unfold meH
  constructor
  · have h := D.word_ok .all .all false true
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pos .all false true
    apply changeValue h
    simp [Sq.value]; ring
  · simp;exact Packed.Enc.zero ..
  · simp;exact Packed.Enc.zero ..

def mctH : Quad := ⟨word .all .pn false false,word .pos .pn false false,0,0⟩

theorem Vars.rep_mctH (D : Vars) : Rep D.base D.a 0 64 mctH (D.c * (1-D.c)) := by
  unfold mctH
  constructor
  · have h := D.word_ok .all .pn false false
    apply changeValue h
    simp [Sq.value]
  · have h := D.word_ok .pos .pn false false
    apply changeValue h
    simp [Sq.value]; ring
  · simp;exact Packed.Enc.zero ..
  · simp;exact Packed.Enc.zero ..

end Letac.Grid
