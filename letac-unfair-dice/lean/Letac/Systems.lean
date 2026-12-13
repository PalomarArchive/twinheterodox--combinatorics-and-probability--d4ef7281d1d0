module

public import Letac.Branch
public import Mathlib.Data.List.Sublists

@[expose] public section
namespace Letac.Packed

def initialSum : ℕ → ℤ
  | 0 => 1
  | i+1 => initialSum i + (16777216 : ℤ)^(i+1)

def sub (js : List ℕ) : ℤ := (js.map initialSum).sum

def block (n : ℕ) (c d : ℤ) :=
  c + (16777216 : ℤ)^(n+1) * (c+d)

def start (n l : ℕ) :=
  if l = n then block n (initialSum n) (-2*initialSum n) else block n (initialSum l) (-initialSum n)

def lower (n l : ℕ) (K : List ℕ) :=
  if l = n then block n (4*sub K - 3*initialSum n) 0
  else block n (sub K - initialSum n) (initialSum n - initialSum l)

def interior (n l i : ℕ) (M : List ℕ) :=
  if l = n then block n (2*sub M + initialSum i - 2*initialSum n) 0
  else block n (sub M - initialSum n) (initialSum i)

def shared (n l : ℕ) (J : List ℕ) (extra : Bool) :=
  if extra then block n (sub J + initialSum n - 2*initialSum l) 0
  else block n (sub J - initialSum l) 0

def nonempty (L : List ℕ) := L.sublists.filter (fun S ↦ !S.isEmpty)

def choices (n : ℕ) := nonempty (List.range n)

def more (n l i : ℕ) :=
  let js := (choices n).filter (fun J ↦ J.contains i)
  js.map (fun J ↦ shared n l J false) ++ js.map (fun J ↦ shared n l J true)

def alternatives (n l i : ℕ) (K M : List ℕ) :=
  if n == 5 && l != n && K.any (fun j ↦ M.contains j) then more n l i else []

def group (n l i : ℕ) (K : List ℕ) : Clause :=
  (nonempty ((List.range n).erase i)).map fun M ↦
    (interior n l i M, alternatives n l i K M)

def groups (n l : ℕ) (K : List ℕ) :=
  (List.range n).reverse.map fun i ↦ group n l i K

def impossible (n l : ℕ) (K : List ℕ) : Prop :=
  ∀ s : Basis (n+1), Zero s (start n l) → Zero s (lower n l K) →
    (∀ i < n, Sat s (group n l i K)) → False

theorem certified (n l : ℕ) (K : List ℕ) (p : Tree)
    (h : verify (n+1) 14 [lower n l K,start n l] (groups n l K) p = true) :
    impossible n l K := by
  intro s h₁ h₂ hs
  apply verify_sound s h
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl
    · exact h₂
    · exact h₁
  · intro g hg
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    exact hs i (List.mem_range.mp (List.mem_reverse.mp hi))

end Letac.Packed
