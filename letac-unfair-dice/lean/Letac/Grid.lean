module

public import Letac.Linear

@[expose] public section
noncomputable section

namespace Letac.Grid
open Packed

/-- An encoding can be placed at the start of any longer sequence. -/
def Fits (n : ℕ) (v : ℕ → ℝ) (m : ℕ) (z : ℤ) (r : ℝ) : Prop :=
  ∀ u : ℕ → ℝ, (∀ i < n, u i = v i) → Enc u m z r

def unit : ℕ → ℝ := fun _ ↦ 1

theorem one : Fits 1 unit 1 1 1 := by
  intro u h
  have he := Enc.step (v := u) (c := 1) (m := 1) (by decide) (by decide) (Enc.zero ..)
  simpa [h 0 (by decide),unit] using he

variable {n m : ℕ} {v : ℕ → ℝ} {z : ℤ} {r : ℝ}

def stack (n : ℕ) (v : ℕ → ℝ) (a b c : ℝ) (i : ℕ) :=
  if i < n then a * v i else if i < 2*n then b * v (i-n) else c * v (i-2*n)

theorem stack_pos (hv : ∀ i, 0 < v i) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (i : ℕ) : 0 < stack n v a b c i := by
  unfold stack
  split
  · exact mul_pos ha (hv _)
  split
  · exact mul_pos hb (hv _)
  · exact mul_pos hc (hv _)

def join (n : ℕ) (z l j k : ℤ) : ℤ :=
  l*z + j*((16777216 : ℤ)^n*z) + k*((16777216 : ℤ)^(2*n)*z)

theorem Fits.extend (h : Fits n v m z r) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (l j k : ℤ) :
    Fits (3*n) (stack n v a b c) ((l.natAbs+j.natAbs+k.natAbs)*m) (join n z l j k)
      ((l*a+j*b+k*c)*r) := by
  intro u hu
  have aux (w : ℕ → ℝ) (d : ℝ) (hp : 0 < d) (he : ∀ i < n, w i = d * v i) : Enc w m z (d*r) := by
    have hd := hp.ne'
    let g := fun i ↦ w i / d
    have hg : ∀ i < n, g i = v i := by
      intro i hi
      exact (congrArg (· / d) (he i hi)).trans (mul_div_cancel_left₀ _ hd)
    have ee : (fun i ↦ d * g i) = w := by
      funext i
      exact mul_div_cancel₀ _ hd
    exact ee ▸ (h g hg).rescale d
  have h₀ := (aux u a ha (by
    intro i hi
    rw [hu i (by omega),stack,ite_eq_left hi])).mul l
  have h₁ := (Enc.pad (v := u) n (aux _ b hb (by
    intro i hi
    rw [hu (i+n) (by omega),stack,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel]))).mul j
  have h₂ := (Enc.pad (v := u) (2*n) (aux _ c hc (by
    intro i hi
    rw [hu (i+2*n) (by omega),stack,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel]))).mul k
  unfold join
  have ht : ((l:ℝ)*a+j*b+k*c)*r = l*(a*r)+j*(b*r)+k*(c*r) := by ring
  rw [Nat.add_mul,Nat.add_mul,ht]
  exact (h₀.add h₁).add h₂

theorem Fits.twice (h : Fits n v m z r) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (l j : ℤ) :
    Fits (2*n) (stack n v a b 1) ((l.natAbs+j.natAbs)*m) (l*z + j*((16777216 : ℤ)^n*z))
      ((l*a+j*b)*r) := by
  intro u hu
  have aux (w : ℕ → ℝ) (d : ℝ) (hp : 0 < d) (he : ∀ i < n, w i = d * v i) : Enc w m z (d*r) := by
    have hd := hp.ne'
    let g := fun i ↦ w i / d
    have hg : ∀ i < n, g i = v i := by
      intro i hi
      exact (congrArg (· / d) (he i hi)).trans (mul_div_cancel_left₀ _ hd)
    have ee : (fun i ↦ d * g i) = w := by
      funext i
      exact mul_div_cancel₀ _ hd
    exact ee ▸ (h g hg).rescale d
  have h₀ := (aux u a ha (by
    intro i hi
    rw [hu i (by omega),stack,ite_eq_left hi])).mul l
  have h₁ := (Enc.pad (v := u) n (aux _ b hb (by
    intro i hi
    rw [hu (i+n) (by omega),stack,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel]))).mul j
  have ht : ((l:ℝ)*a+j*b)*r = l*(a*r)+j*(b*r) := by ring
  rw [Nat.add_mul,ht]
  exact h₀.add h₁

structure Vars where
  a : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  ha : 0 < a ∧ a < 1
  hc : 0 < c ∧ c < 1
  hd : 0 < d ∧ d < 1
  he : 0 < e ∧ e < 1

def square (n : ℕ) (v : ℕ → ℝ) (x : ℝ) :=
  stack n v ((1-x)*(1-x)) (x*(1-x)) (x*x)

def Vars.base (D : Vars) := stack 18 (stack 9 (square 3 (square 1 unit D.a) D.c)
    (1-D.d) D.d 1) (1-D.e) D.e 1

theorem square_pos {x : ℝ} (hx : 0 < x ∧ x < 1) (hv : ∀ i, 0 < v i) (i : ℕ) :
    0 < square n v x i := by
  have hn := sub_pos.mpr hx.2
  exact stack_pos hv (mul_pos hn hn) (mul_pos hx.1 hn) (mul_pos hx.1 hx.1) i

theorem Vars.pos (D : Vars) (i : ℕ) : 0 < D.base i := by
  exact stack_pos (stack_pos
    (square_pos D.hc (square_pos D.ha (fun _ ↦ zero_lt_one)))
    (sub_pos.mpr D.hd.2) D.hd.1 zero_lt_one) (sub_pos.mpr D.he.2) D.he.1 zero_lt_one i

inductive Sq where
  | all | pos | neg | pp | pn | nn

def Sq.rep (u : Sq) (n : ℕ) (z : ℤ) : ℤ :=
  match u with
  | .all => join n z 1 2 1
  | .pos => join n z 0 1 1
  | .neg => join n z 1 1 0
  | .pp => join n z 0 0 1
  | .pn => join n z 0 1 0
  | .nn => join n z 1 0 0

def Sq.value (u : Sq) (x : ℝ) : ℝ :=
  match u with
  | .all => 1
  | .pos => x
  | .neg => 1-x
  | .pp => x*x
  | .pn => x*(1-x)
  | .nn => (1-x)*(1-x)

theorem Fits.weaken (h : Fits n v m z r) {k : ℕ} (le : m ≤ k) : Fits n v k z r :=
  fun u hu ↦ (h u hu).weaken le

theorem Fits.sq (h : Fits n v m z r) {x : ℝ} (hx : 0 < x ∧ x < 1) (u : Sq) :
    Fits (3*n) (square n v x) (4*m) (u.rep n z) (u.value x * r) := by
  have hn := sub_pos.mpr hx.2
  have H := h.extend _ _ _ (mul_pos hn hn) (mul_pos hx.1 hn) (mul_pos hx.1 hx.1)
  cases u
  · have ht := (H 1 2 1).weaken (Nat.mul_le_mul_right m (show _ ≤ 4 by decide))
    unfold square
    rw [show Sq.value .all x = ((1 : ℤ):ℝ)*((1-x)*(1-x))+ ((2 : ℤ):ℝ)*(x*(1-x))+((1 : ℤ):ℝ)*(x*x) by
      simp [Sq.value]; ring]
    exact ht
  · have ht := (H 0 1 1).weaken (Nat.mul_le_mul_right m (show _ ≤ 4 by decide))
    unfold square
    rw [show Sq.value .pos x = ((0 : ℤ):ℝ)*((1-x)*(1-x))+ ((1 : ℤ):ℝ)*(x*(1-x))+((1 : ℤ):ℝ)*(x*x) by
      simp [Sq.value]; ring]
    exact ht
  · have ht := (H 1 1 0).weaken (Nat.mul_le_mul_right m (show _ ≤ 4 by decide))
    unfold square
    rw [show Sq.value .neg x = ((1 : ℤ):ℝ)*((1-x)*(1-x))+ ((1 : ℤ):ℝ)*(x*(1-x))+((0 : ℤ):ℝ)*(x*x) by
      simp [Sq.value]; ring]
    exact ht
  · have ht := (H 0 0 1).weaken (Nat.mul_le_mul_right m (show _ ≤ 4 by decide))
    unfold square
    rw [show Sq.value .pp x = ((0 : ℤ):ℝ)*((1-x)*(1-x))+ ((0 : ℤ):ℝ)*(x*(1-x))+((1 : ℤ):ℝ)*(x*x) by
      simp [Sq.value]]
    exact ht
  · have ht := (H 0 1 0).weaken (Nat.mul_le_mul_right m (show _ ≤ 4 by decide))
    unfold square
    rw [show Sq.value .pn x = ((0 : ℤ):ℝ)*((1-x)*(1-x))+ ((1 : ℤ):ℝ)*(x*(1-x))+((0 : ℤ):ℝ)*(x*x) by
      simp [Sq.value]]
    exact ht
  · have ht := (H 1 0 0).weaken (Nat.mul_le_mul_right m (show _ ≤ 4 by decide))
    unfold square
    rw [show Sq.value .nn x = ((1 : ℤ):ℝ)*((1-x)*(1-x))+ ((0 : ℤ):ℝ)*(x*(1-x))+((0 : ℤ):ℝ)*(x*x) by
      simp [Sq.value]]
    exact ht

def bit (k : Bool) (n : ℕ) (z : ℤ) :=
  if k then (16777216 : ℤ)^n*z else z + (16777216 : ℤ)^n*z

theorem Fits.pair (h : Fits n v m z r) {x : ℝ} (hx : 0 < x ∧ x < 1) (k : Bool) :
    Fits (2*n) (stack n v (1-x) x 1) (2*m) (bit k n z) ((if k then x else 1)*r) := by
  have H := h.twice _ _ (sub_pos.mpr hx.2) hx.1
  cases k
  · have ht := (H 1 1).weaken (Nat.mul_le_mul_right m (show _ ≤ 2 by decide))
    simpa [bit] using ht
  · have ht := (H 0 1).weaken (Nat.mul_le_mul_right m (show _ ≤ 2 by decide))
    simpa [bit] using ht

def word (a c : Sq) (d e : Bool) := bit e 18 (bit d 9 (c.rep 3 (a.rep 1 1)))

theorem Vars.word_ok (D : Vars) (a c : Sq) (d e : Bool) :
    Enc D.base 64 (word a c d e)
      ((if e then D.e else 1) * ((if d then D.d else 1) * (c.value D.c * (a.value D.a * 1)))) :=
  ((((one.sq D.ha a).sq D.hc c).pair D.hd d).pair D.he e) _ (fun _ _ ↦ rfl)

end Letac.Grid

