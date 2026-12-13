module

public import Letac.Grid
public import Letac.Branch

@[expose] public section
noncomputable section

namespace Letac.Grid
open Packed

structure Quad where
  w : ℤ
  x : ℤ
  y : ℤ
  z : ℤ

def Quad.plus (p q : Quad) : Quad := ⟨p.w+q.w,p.x+q.x,p.y+q.y,p.z+q.z⟩
def Quad.opposite (p : Quad) : Quad := ⟨-p.w,-p.x,-p.y,-p.z⟩
def Quad.list (p : Quad) := [p.w,p.x,p.y,p.z]

structure Rep (v : ℕ → ℝ) (a c : ℝ) (m : ℕ) (p : Quad) (u : ℝ) : Prop where
  w : Enc v m p.w u
  x : Enc v m p.x (a*u)
  y : Enc v m p.y (c*u)
  z : Enc v m p.z (a*c*u)

variable {v : ℕ → ℝ} {a c b d : ℝ} {p q : Quad} {m n : ℕ}

theorem Rep.add (h : Rep v a c m p b) (g : Rep v a c n q d) :
    Rep v a c (m+n) (p.plus q) (b+d) :=
  ⟨h.w.add g.w, by rw [mul_add];exact h.x.add g.x, by rw [mul_add];exact h.y.add g.y,
    by rw [mul_add];exact h.z.add g.z⟩

theorem Rep.neg (h : Rep v a c m p b) :
    Rep v a c m p.opposite (-b) := by
  constructor
  · simpa [Quad.opposite] using h.w.mul (-1)
  · simpa [Quad.opposite] using h.x.mul (-1)
  · simpa [Quad.opposite] using h.y.mul (-1)
  · simpa [Quad.opposite] using h.z.mul (-1)

abbrev Pick := Quad × List ℕ

def append (i : ℕ) (p : Quad) (row : List Pick) :=
  row ++ row.map (fun e ↦ (p.plus e.1, i::e.2))

def Possible (v : ℕ → ℝ) (a c : ℝ) (f : ℕ → ℝ) (m : ℕ) (row : List Pick) (b : ℝ) : Prop :=
  ∃ e ∈ row, Rep v a c m e.1 b ∧ ∀ i ∈ e.2, f i = 1

variable {f : ℕ → ℝ} {row : List Pick} {i : ℕ}

theorem Rep.init (h : Rep v a c m p b) : Possible v a c f m [(p,[])] b :=
  ⟨_,List.mem_singleton_self _,h,by simp⟩

theorem Possible.step (h : Possible v a c f m row b) (g : Rep v a c n q d)
    (hi : f i = 0 ∨ f i = 1) :
    Possible v a c f (n+m) (append i q row) (f i*d+b) := by
  obtain ⟨e,he,hr,hf⟩ := h
  rcases hi with h|h
  · rw [h,zero_mul,zero_add]
    have hn := Nat.le_add_left m n
    exact ⟨e,List.mem_append_left _ he,⟨hr.w.weaken hn,hr.x.weaken hn,hr.y.weaken hn,
      hr.z.weaken hn⟩,hf⟩
  · rw [h,one_mul]
    refine ⟨_,List.mem_append_right _ (List.mem_map_of_mem (f :=
      fun e : Pick ↦ (q.plus e.1,i::e.2)) he),g.add hr,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact h
    · exact hf _ hj

def Agrees (v : ℕ → ℝ) (xs : List ℤ) : Prop := ∀ x ∈ xs, Enc v 512 x 0

def Allowed (v : ℕ → ℝ) (f : ℕ → ℝ) (row : List Pick) : Prop :=
  ∃ e ∈ row, Agrees v e.1.list ∧ ∀ i ∈ e.2, f i = 1

theorem Possible.finish (h : Possible v a c f m row b) (hm : m ≤ 512) (hb : b = 0) :
    Allowed v f row := by
  subst b
  obtain ⟨e,he,hr,hf⟩ := h
  refine ⟨e,he,?_,hf⟩
  intro z hz
  simp only [Quad.list,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact hr.w.weaken hm
  · simpa using hr.x.weaken hm
  · simpa using hr.y.weaken hm
  · simpa using hr.z.weaken hm

variable {xs : List ℤ}

theorem Agrees.atIndex (h : Agrees v xs) (i : ℕ) : Enc v 512 (lookup xs i) 0 := by
  unfold lookup
  cases he : xs[i]? with
  | none => exact Enc.zero ..
  | some a => exact h a (List.mem_of_getElem? he)

def blend (xs : List ℤ) : ℕ → ℕ → ℤ × ℕ
  | 0,_ => (0,0)
  | n+1,x =>
    if x == 0 then (0,0) else
    let z := blend xs n (x / 16777216)
    (coeff x * lookup xs (x%128) + z.1, (x / 256 % 65536) + z.2)

theorem blend_sound (h : Agrees v xs) (n x : ℕ) :
    Enc v ((blend xs n x).2 * 512) (blend xs n x).1 0 := by
  induction n generalizing x with
  | zero => exact .zero ..
  | succ n ih =>
    rw [blend]
    split
    · exact .zero ..
    · have he := Enc.mul (h.atIndex (x%128)) (coeff x)
      have hc : (coeff x).natAbs = x / 256 % 65536 := by
        by_cases hp : x % 256 < 128
        · exact congrArg Int.natAbs (show coeff x = Int.ofNat (x/256%65536) by simp only [coeff,hp,ite_true])
        · simp only [coeff,hp,ite_false,Int.natAbs_neg];rfl
      have hh := he.add (ih (x/16777216))
      rw [hc,mul_zero,zero_add,← Nat.add_mul] at hh
      exact hh

def checkMass (xs : List ℤ) (k : ℕ) : Bool :=
  let t := blend xs 40 (k/64)
  decide (t.2 < 16384) && good (t.1 - (16777216 : ℤ)^(k%64))

theorem checkMass_sound (hv : ∀ i, 0 < v i) (h : Agrees v xs) {k : ℕ}
    (hk : checkMass xs k = true) : False := by
  simp only [checkMass,Bool.and_eq_true,decide_eq_true_eq] at hk
  have he := blend_sound h 40 (k/64)
  let j := k%64
  have hu : Enc (fun i ↦ v (i+j)) 1 1 (v j) := by
    have ht := Enc.step (v := fun i ↦ v (i+j)) (c := 1) (m := 1)
      (by decide) (by decide) (Enc.zero ..)
    simpa using ht
  have hd := (Enc.pad (v := v) j hu).mul (-1)
  simp only [mul_one] at hd
  have hh := he.add hd
  rw [neg_one_mul,← sub_eq_add_neg,Int.cast_neg,Int.cast_one,neg_one_mul,zero_add] at hh
  dsimp only [j] at hh
  have hn := hh.nonneg (by have := hk.1;norm_num;omega) (fun i ↦ (hv i).le) (good_sound hk.2)
  exact (hv j).not_ge (neg_nonneg.mp hn)

end Letac.Grid

