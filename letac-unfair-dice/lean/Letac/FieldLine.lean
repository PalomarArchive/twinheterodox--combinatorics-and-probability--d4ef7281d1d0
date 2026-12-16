module

public import Letac.Convolution

@[expose] public section
noncomputable section
namespace Letac
open Finset

namespace Fields

def atEnd (d : Bool) (A : Die) := extreme d A.labels A.nonempty

def place (d : Bool) (A : Die) (k : ℤ) :=
  if d then atEnd d A + k else atEnd d A - k

def dist (d : Bool) (A : Die) (i : ℤ) :=
  if d then i - atEnd d A else atEnd d A - i

def line (d : Bool) (B : Die) (k : ℤ) := B.coeff (place d B k)

structure Relation (b : ℤ → ℝ) (t u : ℤ) (a c : ℝ) where
  S : Finset ℤ
  step : ℤ → ℤ
  positive : ∀ i ∈ S, 0 < step i
  ht : 0 < t
  hu : 0 < u
  start : b 0 = 1
  below : ∀ k, k < 0 → b k = 0
  convolution : ∀ k, ∃ z : ℤ,
    b k + (∑ i ∈ S, b (k - step i)) + a * b (k-t) + c * b (k-u) = z

variable {A B : Die} {x y : ℤ} {d : Bool}

theorem dist_pos (hi : x ∈ A.labels) (hne : x ≠ atEnd d A) : 0 < dist d A x := by
  have h := extreme_le (d:=d) A.nonempty hi
  unfold dist atEnd
  unfold atEnd at hne
  cases d
  · have := h.2 rfl
    simp only [Bool.false_eq_true,ite_false]
    omega
  · have := h.1 rfl
    simp only [ite_true]
    omega

theorem light_pos (h : uniform A B) (hx : x ∈ A.light) (d : Bool) : 0 < dist d A x :=
  dist_pos (mem_filter.mp hx).1 (fun he => (h.maximal (extreme_pairs d A B)).1
    (show atEnd d A ∈ A.light from he ▸ hx))

theorem plain_sum (h : uniform A B) (k : ℤ) :
    ∃ z : ℤ, (∑ i ∈ A.labels, A.weight i * B.coeff (k-i)) = z := by
  have e : (∑ i ∈ A.labels, A.weight i * B.coeff (k-i)) =
      ∑ p ∈ pairs A B k, A.weight p.1 * B.weight p.2 := by
    simp only [Die.coeff,mul_ite,mul_zero,← sum_filter]
    symm
    refine sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · rintro ⟨i,j⟩ hp
      obtain ⟨hi,hj,rfl⟩ := mem_pairs.mp hp
      exact mem_filter.mpr ⟨hi,by simpa using hj⟩
    · rintro ⟨i,j⟩ h₁ ⟨i',j'⟩ h₂ he
      have := (mem_pairs.mp h₁).2.2
      have := (mem_pairs.mp h₂).2.2
      change i = i' at he
      rw [Prod.mk.injEq]
      omega
    · intro i hi
      exact ⟨(i,k-i),mem_pairs.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2,by omega⟩,rfl⟩
    · rintro ⟨i,j⟩ hp
      obtain ⟨_,_,rfl⟩ := mem_pairs.mp hp
      simp
  rw [e]
  by_cases hn : (pairs A B k).Nonempty
  · exact ⟨1,by rw [h.normalized hn,Int.cast_one]⟩
  · exact ⟨0,by simp [not_nonempty_iff_eq_empty.mp hn]⟩

theorem line_relation (h : uniform A B) (hxy : A.light = {x,y}) (hne : x ≠ y) (d : Bool) :
    Nonempty (Relation (line d B) (dist d A x) (dist d A y) (A.weight x) (A.weight y)) := by
  have hx : x ∈ A.light := by simp [hxy]
  have hy : y ∈ A.light := by simp [hxy]
  let e := atEnd d A
  have hm : e ∈ A.labels := extreme_mem ..
  have hn : e ∉ A.light := (h.maximal (extreme_pairs d A B)).1
  have hx' : x ≠ e := fun he => hn (he ▸ hx)
  have hy' : y ≠ e := fun he => hn (he ▸ hy)
  let S := ((A.labels.erase x).erase y).erase e
  refine ⟨⟨S,dist d A,?_,light_pos h hx d,light_pos h hy d,?_,?_,?_⟩⟩
  · intro i hi
    simp only [S,mem_erase] at hi
    exact dist_pos hi.2.2.2 hi.1
  · have hb : atEnd d B ∈ B.labels := extreme_mem ..
    have he : place d B 0 = atEnd d B := by simp [place]
    rw [line,he,Die.coeff,ite_eq_left hb,h.swap.unit hb (h.swap.maximal (extreme_pairs d B A)).1]
  · intro k hk
    have hn : place d B k ∉ B.labels := by
      intro hi
      have hb := extreme_le (d:=d) B.nonempty hi
      unfold place atEnd at hb
      cases d
      · have ha := hb.2 rfl
        simp only [Bool.false_eq_true,ite_false] at ha
        omega
      · have ha := hb.1 rfl
        simp only [ite_true] at ha
        omega
    rw [line,Die.coeff,ite_eq_right hn]
  · intro k
    obtain ⟨z,hz⟩ := plain_sum h (e+place d B k)
    have eq (i : ℤ) : B.coeff (e+place d B k-i) = line d B (k-dist d A i) := by
      unfold line
      congr 1
      unfold e place dist
      split <;> omega
    simp_rw [eq] at hz
    rw [← add_sum_erase _ _ (mem_filter.mp hx).1,
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm,(mem_filter.mp hy).1⟩),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hy'.symm,mem_erase.mpr ⟨hx'.symm,hm⟩⟩),
        h.unit hm hn,show dist d A e = 0 by simp [e,dist],sub_zero,one_mul] at hz
    have hs : ∀ i ∈ S, A.weight i * line d B (k-dist d A i) = line d B (k-dist d A i) := by
      intro i hi
      simp only [S,mem_erase] at hi
      rw [h.unit hi.2.2.2 (by simp [hxy,hi.2.1,hi.2.2.1]),one_mul]
    refine ⟨z,?_⟩
    rw [sum_congr rfl hs] at hz
    linarith only [hz]

end Fields
end Letac
