module

public import Mathlib.RingTheory.LocalRing.Basic

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public import Mathlib.GroupTheory.Torsion

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log

public import Mathlib.Algebra.Polynomial.Laurent

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Ideal.Maps

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial

/-- Column j of the ordinary Carlitz presentation in the signed basis of Section 3.
The sign of an entry is a product of a row sign and a column sign. -/
def column (a b c : ℕ) (j i : Fin a) : ℤ :=
  (((X-1)^(b+c) * X^i.val : ℤ[X])).coeff (b+j.val)

def relations (a b c : ℕ) : Submodule ℤ (Fin a → ℤ) :=
  Submodule.span ℤ (Set.range (column a b c))

abbrev Presented (a b c : ℕ) := (Fin a → ℤ) ⧸ relations a b c

/-- Choose a shortest side for the size of the presentation. -/
abbrev TilingGroup (a b c : ℕ) :=
  Presented (min a (min b c)) (max (min a b) (min (max a b) c)) (max a (max b c))

def Generated (G : Type*) [AddCommGroup G] (n : ℕ) :=
  ∃ s : Fin n → G, Submodule.span ℤ (Set.range s) = ⊤

/-- The cyclotomic multiplicity in the residue formula of Section 7. -/
def level (a b c d : ℕ) : ℕ :=
  let x := a%d
  let y := b%d
  let z := c%d
  let s := x+y+z
  min (min (min x y) (min z (d-x))) (min (min (d-y) (d-z)) (min (s-d) (2*d-s)))

open Module Finset

universe u

abbrev Tests (G : Type u) [AddCommGroup G] (p : ℕ) := G →ₗ[ℤ] ZMod p

/-- The hyperfactorial in the cleared MacMahon product. -/
def qB (n : ℕ) : ℤ[X] := ∏ i ∈ range n, ∏ j ∈ range i, (X^(j+1)-1)

/-- Candidate factorization of the box volume polynomial. -/
def volume (a b c : ℕ) : ℤ[X] :=
  ∏ d ∈ Icc 1 (a+b+c), cyclotomic d ℤ ^ level a b c d

theorem cyclic_classification (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsAddCyclic (TilingGroup a b c) ↔
    a = 1 ∨ b = 1 ∨ c = 1 ∨
    (a = 2 ∧ b = 2 ∧ c = 4) ∨ (a = 2 ∧ b = 4 ∧ c = 2) ∨ (a = 4 ∧ b = 2 ∧ c = 2) := by
  sorry

theorem exceptional_iso : Nonempty (TilingGroup 2 2 4 ≃+ ZMod 105) := by
  sorry

theorem minimum_generators (a b c n : ℕ) : Generated (TilingGroup a b c) n ↔
    ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → level a b c (p^j) ≤ n := by
  sorry

theorem rank_iff (p a b c r : ℕ) [Fact p.Prime] (hr : 0 < r) :
    r ≤ finrank (ZMod p) (Tests (Presented a b c) p) ↔ ∃ j : ℕ, 0 < j ∧ r ≤ level a b c (p^j) := by
  sorry

theorem macmahon (a b c : ℕ) :
    volume a b c * (qB (a+b) * qB (a+c) * qB (b+c)) =
      qB (a+b+c) * qB a * qB b * qB c := by
  sorry

def Good (N k d : ℕ) : Prop := k % d ≤ N % d

instance (N k d : ℕ) : Decidable (Good N k d) := by
  unfold Good
  infer_instance

def carries (N k : ℕ) := (Icc 1 N).filter fun d ↦ ¬Good N k d

def commonFactors (N l u : ℕ) := (Icc 1 N).filter fun d ↦ ∀ k ∈ Icc l u, ¬Good N k d

def gaussian (N k : ℕ) : ℤ[X] := ∏ d ∈ carries N k, cyclotomic d ℤ

def commonProduct (N l u : ℕ) : ℤ[X] := ∏ d ∈ commonFactors N l u, cyclotomic d ℤ

def qFactorial (n : ℕ) : ℤ[X] := ∏ j ∈ range n, (X^(j+1)-1)

theorem gaussian_factorial (N k : ℕ) (hk : k ≤ N) :
    gaussian N k * qFactorial k * qFactorial (N-k) = qFactorial N := by
  sorry

theorem common_monic (N l u : ℕ) : (commonProduct N l u).Monic := by
  sorry

theorem common_dvd_iff (N : ℕ) {l u : ℕ} (hlu : l ≤ u) (p : ℤ[X]) :
    p ∣ commonProduct N l u ↔ ∀ k ∈ Icc l u, p ∣ gaussian N k := by
  sorry

theorem interval_ideal (N : ℕ) {l u : ℕ} (hlu : l ≤ u) :
    Ideal.span (gaussian N '' (↑(Icc l u) : Set ℕ)) =
      Ideal.span ({commonProduct N l u} : Set ℤ[X]) := by
  sorry

theorem gaussian_one (N k : ℕ) (hk : k ≤ N) :
    eval 1 (gaussian N k) = (N.choose k:ℤ) := by
  sorry

theorem interval_integer_ideal (N : ℕ) {l u : ℕ} (hlu : l ≤ u) (hu : u ≤ N) :
    Ideal.span ((fun k ↦ (N.choose k:ℤ)) '' (↑(Icc l u) : Set ℕ)) =
      Ideal.span ({eval 1 (commonProduct N l u)} : Set ℤ) := by
  sorry

theorem carlitz_entry_ideal {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    Ideal.span (Set.range fun z : Fin a × Fin a ↦ column a b c z.1 z.2) =
      Ideal.span ({eval 1 (commonProduct (b+c) (b+1-a) (min (b+a-1) (b+c)))} : Set ℤ) := by
  sorry

def weighted (N k : ℕ) : ℤ[X] :=
  (∏ i ∈ range N, (1 + C ((X:ℤ[X])^i) * X : Polynomial (ℤ[X]))).coeff k

theorem weighted_gaussian (N k : ℕ) (hk : k ≤ N) :
    weighted N k = X^(k.choose 2) * gaussian N k := by
  sorry

def weightedEntry (a b c : ℕ) (i j : Fin a) : ℤ[X] :=
  if i.val ≤ b+j.val then weighted (b+c) (b+j.val-i.val) else 0

theorem weighted_ideal_map {R : Type*} [CommRing R] (f : ℤ[X] →+* R) (hf : IsUnit (f X))
    {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    Ideal.span (Set.range fun z : Fin a × Fin a ↦ f (weightedEntry a b c z.1 z.2)) =
      Ideal.span ({f (commonProduct (b+c) (b+1-a) (min (b+a-1) (b+c)))} : Set R) := by
  sorry

def smithProduct (a b c j : ℕ) : ℤ[X] :=
  ∏ d ∈ (Icc 1 (a+b+c)).filter (fun d ↦ a+1-j ≤ level a b c d), cyclotomic d ℤ

theorem first_common {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    commonProduct (b+c) (b+1-a) (min (b+a-1) (b+c)) = smithProduct a b c 1 := by
  sorry

theorem weighted_first_ideal {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    Ideal.span (Set.range fun z : Fin a × Fin a ↦ toLaurent (weightedEntry a b c z.1 z.2)) =
      Ideal.span ({toLaurent (smithProduct a b c 1)} : Set (LaurentPolynomial ℤ)) := by
  sorry

theorem ordinary_first_ideal {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    Ideal.span (Set.range fun z : Fin a × Fin a ↦ column a b c z.1 z.2) =
      Ideal.span ({eval 1 (smithProduct a b c 1)} : Set ℤ) := by
  sorry

theorem smith_chain (a b c : ℕ) {i j : ℕ} (h : i ≤ j) :
    smithProduct a b c i ∣ smithProduct a b c j := by
  sorry

theorem smith_volume (a b c : ℕ) :
    (∏ j ∈ Icc 1 a, smithProduct a b c j) = volume a b c := by
  sorry

open Matrix

def carlitz (a b c : ℕ) : Matrix (Fin a) (Fin a) (ℤ[X]) := Matrix.of (weightedEntry a b c)

theorem carlitz_det (a b c : ℕ) :
    (carlitz a b c).det = X^(a*b.choose 2) * volume a b c := by
  sorry

def periodProduct (L : ℕ) : ℤ[X] :=
  ∏ d ∈ Icc 1 L, (cyclotomic d ℤ) ^ (if d = 1 then 0 else 1 : ℕ)

def clearing (a b c : ℕ) : ℤ[X] :=
  X^((c+b)*(a+b+c)) * periodProduct (a+b+c-1)

theorem carlitz_clearing (a b c : ℕ) :
    ∃ B : Matrix (Fin a) (Fin a) (ℤ[X]),
      carlitz a b c * B = clearing a b c • (1 : Matrix (Fin a) (Fin a) (ℤ[X])) := by
  sorry

def minorProduct (a b c k : ℕ) : ℤ[X] :=
  ∏ d ∈ Icc 1 (a+b+c), (cyclotomic d ℤ)^(level a b c d - (a-k))

theorem polynomial_minors {a k : ℕ} (b c : ℕ) (u v : Fin k ↪ Fin a) :
    minorProduct a b c k ∣ ((carlitz a b c).submatrix u v).det := by
  sorry

def minorIdeal {R : Type*} [CommRing R] {a : ℕ} (A : Matrix (Fin a) (Fin a) R) (k : ℕ) :
    Ideal R := Ideal.span (Set.range fun z : (Fin k ↪ Fin a) × (Fin k ↪ Fin a) ↦
      (A.submatrix z.1 z.2).det)

def rationalPoly : ℤ[X] →+* ℚ[X] := mapRingHom (Int.castRingHom ℚ)

def laurentMap : ℤ[X] →+* LaurentPolynomial ℚ := Polynomial.toLaurent.comp rationalPoly

theorem prefix_product {a k : ℕ} (b c : ℕ) (hk : k ≤ a) :
    (∏ j ∈ Icc 1 k, smithProduct a b c j) = minorProduct a b c k := by
  sorry

theorem weighted_smith (a b c : ℕ) :
    (∀ i j : ℕ, i ≤ j → laurentMap (smithProduct a b c i) ∣ laurentMap (smithProduct a b c j)) ∧
    ∀ k : ℕ, k ≤ a → minorIdeal ((carlitz a b c).map laurentMap) k =
      Ideal.span ({∏ j ∈ Icc 1 k, laurentMap (smithProduct a b c j)} : Set (LaurentPolynomial ℚ)) := by
  sorry

theorem smith_nonunits {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ j ∈ Icc 1 a, ¬ IsUnit (laurentMap (smithProduct a b c j)) ↔
      a - min a (min b c) < j := by
  sorry

def ordinary (a b c : ℕ) : Matrix (Fin a) (Fin a) ℤ :=
  Matrix.of fun i j ↦ column a b c j i

theorem integer_minors {a k : ℕ} (b c : ℕ) (u v : Fin k ↪ Fin a) :
    eval 1 (minorProduct a b c k) ∣ ((ordinary a b c).submatrix u v).det := by
  sorry

theorem ordinary_det (a b c : ℕ) :
    Associated (ordinary a b c).det (eval 1 (volume a b c)) := by
  sorry

def L (n : ℕ) := (Icc 1 n).lcm id

theorem exponent_bound {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    (∀ x : Presented a b c, eval 1 (smithProduct a b c a) • x = 0) ∧
      eval 1 (smithProduct a b c a) ∣ (L (a+b+c-1):ℤ) := by
  sorry

theorem group_order (a b c : ℕ) :
    Nat.card (Presented a b c) = (eval 1 (volume a b c)).natAbs := by
  sorry

def activePowers (a b c p : ℕ) : Finset ℕ :=
  (Icc 1 (Nat.log p (a+b+c))).filter (fun j ↦ 0 < level a b c (p^j))

theorem active_iff {a b c p j : ℕ} [hp : Fact p.Prime] :
    j ∈ activePowers a b c p ↔ 0 < j ∧ 0 < level a b c (p^j) := by
  sorry

theorem order_valuation (a b c p : ℕ) [Fact p.Prime] :
    (Nat.card (Presented a b c)).factorization p =
      ∑ j ∈ activePowers a b c p, level a b c (p^j) := by
  sorry

theorem exponent_valuation (a b c p : ℕ) [Fact p.Prime] :
    (eval 1 (smithProduct a b c a)).natAbs.factorization p = (activePowers a b c p).card := by
  sorry

abbrev Primary (G : Type u) [AddCommGroup G] (p : ℕ) :=
  (AddCommGroup.primaryComponent G p).toIntSubmodule

def peak (a b c p : ℕ) : ℕ :=
  (activePowers a b c p).sup fun j ↦ level a b c (p^j)

def second (a b c p : ℕ) : ℕ :=
  (∑ j ∈ activePowers a b c p, level a b c (p^j)) - peak a b c p

theorem peak_rank (a b c p : ℕ) [Fact p.Prime] :
    finrank (ZMod p) (Tests (Presented a b c) p) = peak a b c p := by
  sorry

theorem primary_classification {a : ℕ} (ha : 0 < a) (b c p : ℕ) [Fact p.Prime]
    (ht : (activePowers a b c p).card ≤ 2) :
    let v := peak a b c p
    let u := second a b c p
    u ≤ v ∧ Nonempty (Primary (Presented a b c) p ≃+
      (Fin (v-u) → ZMod p) × (Fin u → ZMod (p^2))) := by
  sorry

theorem two_active_of_cube (a b c p : ℕ) [hp : Fact p.Prime] (h : a + b + c - 1 < p ^ 3) :
    (activePowers a b c p).card ≤ 2 := by
  sorry

def multiples (G : Type u) [AddCommGroup G] (p : ℕ) : Submodule ℤ G := LinearMap.range (p • LinearMap.id : G →ₗ[ℤ] G)

theorem ordinary_rank (a b c p : ℕ) [Fact p.Prime] :
    Nonempty (((Presented a b c) ⧸ multiples (Presented a b c) p) ≃+
      (Fin (peak a b c p) → ZMod p)) := by
  sorry

/-- Lattice coordinates for the two orientations. The first layer consists
of the initial right triangles and the last of the terminal left triangles. -/
abbrev RightTriangle (a b c : ℕ) :=
  {z : ℕ × ℕ // z.1 < b+c ∧ z.2 < a+z.1 ∧ z.2 < a+b ∧ z.1 ≤ c+z.2}

abbrev LeftTriangle (a b c : ℕ) :=
  {z : ℕ × ℕ // 0 < z.1 ∧ z.1 ≤ b+c ∧ z.2 < a+z.1 ∧ z.2 < a+b ∧ z.1 ≤ c+z.2}

def mark (a b c t i : ℕ) : RightTriangle a b c →₀ ℤ :=
  if h : t < b+c ∧ i < a+t ∧ i < a+b ∧ t ≤ c+i then
    Finsupp.single ⟨(t,i),h⟩ 1 else 0

/-- Sum of the three adjacent generators, dropping neighbors beyond the boundary. -/
def placement (a b c : ℕ) (z : LeftTriangle a b c) : RightTriangle a b c →₀ ℤ :=
  let t := z.val.1
  let i := z.val.2
  mark a b c t i + mark a b c (t-1) i +
    (if i = 0 then 0 else mark a b c (t-1) (i-1))

def neighbors (a b c : ℕ) : Submodule ℤ (RightTriangle a b c →₀ ℤ) :=
  Submodule.span ℤ (Set.range (placement a b c))

abbrev TriangleGroup (a b c : ℕ) := (RightTriangle a b c →₀ ℤ) ⧸ neighbors a b c

theorem triangle_presentation (a b c : ℕ) :
    Nonempty (TriangleGroup a b c ≃+ Presented a b c) := by
  sorry

theorem triangle_generators (a b c n : ℕ) : Generated (TriangleGroup a b c) n ↔
    ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → level a b c (p^j) ≤ n := by
  sorry

theorem triangle_cyclic (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsAddCyclic (TriangleGroup a b c) ↔
    a = 1 ∨ b = 1 ∨ c = 1 ∨
    (a = 2 ∧ b = 2 ∧ c = 4) ∨ (a = 2 ∧ b = 4 ∧ c = 2) ∨ (a = 4 ∧ b = 2 ∧ c = 2) := by
  sorry

theorem cyclic_order {a b c : ℕ} (h : IsAddCyclic (TriangleGroup a b c)) :
    Nonempty (TriangleGroup a b c ≃+ ZMod (eval 1 (volume a b c)).natAbs) := by
  sorry

theorem cube_generators (n : ℕ) (hn : 0 < n) :
    Generated (TriangleGroup n n n) n ∧
      (¬Generated (TriangleGroup n n n) (n-1) ↔ ∃ k : ℕ, n = 2^k) := by
  sorry

theorem ordinary_two_smith (b c : ℕ) :
    let s := fun j ↦ eval 1 (smithProduct 2 b c j)
    s 1 ∣ s 2 ∧
    Ideal.span (Set.range fun z : Fin 2 × Fin 2 ↦ column 2 b c z.1 z.2) =
      Ideal.span ({s 1} : Set ℤ) ∧
    Associated (ordinary 2 b c).det (s 1 * s 2) ∧
    s 1 * s 2 = eval 1 (volume 2 b c) := by
  sorry

theorem local_smith_two (b c : ℕ) {R : Type u} [CommRing R] [IsLocalRing R]
    (f : ℤ[X] →+* R) (hf : IsUnit (f X)) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) R, IsUnit P ∧ IsUnit Q ∧
      ∃ d : R, P * (carlitz 2 b c).map f * Q = f (smithProduct 2 b c 1) • !![1,0;0,d] := by
  sorry

end TilingBoxes
