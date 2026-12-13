module

public import LetacRolls.Classes

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset Polynomial

def gaps (d : ℕ) := ((univ : Finset (Fin (d-1))) ×ˢ univ).filter
  (fun p : Fin (d-1) × Fin (d-1) ↦ p.1 < p.2)

abbrev Gap (d : ℕ) := ↥(gaps d)

theorem gap_count (d : ℕ) : Fintype.card (Gap d) = (d-1)*(d-2)/2 := by
  rw [Fintype.card_coe,gaps,card_product_filter_lt,card_univ,Fintype.card_fin,
    Nat.choose_two_right,Nat.sub_sub]

variable {d : ℕ}

def left (p : Gap d) : Fin d := ⟨p.val.1.val,by have := p.val.1.isLt;omega⟩
def right (p : Gap d) : Fin d := ⟨p.val.2.val+1,by have := p.val.2.isLt;omega⟩

theorem gap (p : Gap d) : (left p).val + 1 < (right p).val :=
  Nat.succ_lt_succ (mem_filter.mp p.property).2

def low (p : Gap d) : Fin d :=
  ⟨((left p).val + (right p).val)/2,by omega⟩
def high (p : Gap d) : Fin d :=
  ⟨((left p).val + (right p).val+1)/2,by omega⟩

theorem near (p : Gap d) : (low p).val ≤ (high p).val ∧ (high p).val ≤ (low p).val+1 := by
  unfold low high
  dsimp
  omega

theorem endpoints {p q : Gap d} (he : left p = left q) (he' : right p = right q) : p=q := by
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · exact congrArg (@Fin.val d) he
  · exact Nat.succ.inj (congrArg Fin.val he')

variable {A B : Die} {a : ℝ}

def Last.pol (l : Last a d) (B : Die) (i : ℕ) := project B (shift (a^i) l.f)

theorem Last.step (l : Last a d) (c : Chart A a) (h : uniform A B) {i j : ℕ}
    (hi : i+1 < d) (hj : j+1 < d) :
    l.pol B i * l.pol B (j+1) = l.pol B (i+1) * l.pol B j := by
  have he (k : ℕ) : shift a (shift (a^k) l.f) = shift (a^(k+1)) l.f := by
    ext x
    simp only [shift_apply,pow_succ,mul_assoc]
  have hm := c.symmetry h (f:=shift (a^i) l.f) (g:=shift (a^j) l.f)
    (by simpa using l.below i hi) (by simpa using l.below j hj)
  rw [he,he,mul_comm (project B (shift (a^j) l.f))] at hm
  exact hm

theorem Last.center (l : Last a d) (c : Chart A a) (h : uniform A B) (i j : ℕ)
    (hle : i ≤ j) (hj : j < d) :
    l.pol B i * l.pol B j = l.pol B ((i+j)/2) * l.pol B ((i+j+1)/2) := by
  by_cases hs : j ≤ i+1
  · rw [show (i+j)/2=i by omega,show (i+j+1)/2=j by omega]
  have t := l.step c h (i:=i) (j:=j-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at t
  rw [t,l.center c h (i+1) (j-1) (by omega) (by omega),show i+1+(j-1)=i+j by omega]
termination_by j

theorem Last.products (l : Last a d) (c : Chart A a) (h : uniform A B) (p : Gap d) :
    combine (classMask B) ((l.rows B).row (left p)) *
      combine (classMask B) ((l.rows B).row (right p)) =
    combine (classMask B) ((l.rows B).row (low p)) *
      combine (classMask B) ((l.rows B).row (high p)) := by
  have ev (i : Fin d) : combine (classMask B) ((l.rows B).row i) = l.pol B i.val :=
    assemble B (l.atIndex i)
  simp only [ev]
  exact l.center c h (left p).val (right p).val (by have := gap p;omega) (right p).isLt

end Letac.Rolls
