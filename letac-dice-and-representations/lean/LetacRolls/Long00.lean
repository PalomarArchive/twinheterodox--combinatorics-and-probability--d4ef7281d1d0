module

public import LetacRolls.Palette

@[expose] public section
namespace Letac.Rolls
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def long00 : List Palette := [
  ((-3, 4, 0), (-1, 2, 0), (0, 0, 1)),
  ((-3, 5, -1), (-1, 2, 0), (1, -1, 1)),
  ((-3, 6, -3), (-1, 2, 0), (2, -3, 1)),
  ((-3, 7, -4), (-1, 3, -1), (1, -2, 1)),
  ((-2, 1, 1), (-1, 1, 1), (0, 0, 1)),
  ((-2, 1, 2), (-1, 2, 0), (0, 0, 1)),
  ((-2, 2, 0), (-1, 2, 0), (0, 0, 1)),
  ((-2, 2, 0), (-1, 2, 0), (1, -2, 1)),
  ((-2, 2, 1), (-1, 2, 0), (0, 0, 1)),
  ((-2, 2, 1), (-1, 2, 0), (1, -1, 1))]

theorem long00_ok : batch long00 :=
  ⟨exclusion (p:=cubic ((-3, 4, 0):Triple)) (c:=quadratic ((-1, 2, 0):Triple)) (d:=quadratic ((0, 0, 1):Triple))
    ⟨5,3,2⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=7 then 1 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=6 then 1 else 0), 7, by decide +kernel⟩),
  exclusion (p:=cubic ((-3, 5, -1):Triple)) (c:=quadratic ((-1, 2, 0):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨5,3,2⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=7 then 1 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=6 then 1 else 0), 7, by decide +kernel⟩),
  exclusion (p:=cubic ((-3, 6, -3):Triple)) (c:=quadratic ((-1, 2, 0):Triple)) (d:=quadratic ((2, -3, 1):Triple))
    ⟨5,3,2⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=7 then 1 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=6 then 1 else 0), 7, by decide +kernel⟩),
  exclusion (p:=cubic ((-3, 7, -4):Triple)) (c:=quadratic ((-1, 3, -1):Triple)) (d:=quadratic ((1, -2, 1):Triple))
    ⟨5,3,2⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=5 then -1 else if x=6 then -2 else if x=7 then -4 else 0)
      (fun x y ↦ if x=1 ∧ y=4 then 1 else if x=1 ∧ y=5 then 1 else if x=2 ∧ y=5 then -5 else if x=2 ∧ y=7 then 2 else if x=3 ∧ y=3 then -2 else if x=3 ∧ y=5 then 4 else if x=3 ∧ y=7 then -2 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=6 then 1 else if x=6 ∧ y=7 then 6 else 0), 6, by decide +kernel⟩),
  exclusion (p:=cubic ((-2, 1, 1):Triple)) (c:=quadratic ((-1, 1, 1):Triple)) (d:=quadratic ((0, 0, 1):Triple))
    ⟨4,3,2⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=6 then 1 else if x=2 ∧ y=7 then 1 else if x=5 ∧ y=6 then 1 else 0), 6, by decide +kernel⟩),
  exclusion (p:=cubic ((-2, 1, 2):Triple)) (c:=quadratic ((-1, 2, 0):Triple)) (d:=quadratic ((0, 0, 1):Triple))
    ⟨4,3,2⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=7 then 1 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=6 then 1 else if x=6 ∧ y=7 then 1 else 0), 7, by decide +kernel⟩),
  exclusion (p:=cubic ((-2, 2, 0):Triple)) (c:=quadratic ((-1, 2, 0):Triple)) (d:=quadratic ((0, 0, 1):Triple))
    ⟨4,3,2⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=7 then 1 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=6 then 1 else 0), 7, by decide +kernel⟩),
  exclusion (p:=cubic ((-2, 2, 0):Triple)) (c:=quadratic ((-1, 2, 0):Triple)) (d:=quadratic ((1, -2, 1):Triple))
    ⟨5,3,2⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=2 then -2 else if x=6 then -9 else if x=7 then -2 else 0)
      (fun x y ↦ if x=1 ∧ y=1 then -2 else if x=1 ∧ y=2 then 2 else if x=1 ∧ y=3 then -2 else if x=2 ∧ y=3 then 2 else if x=2 ∧ y=5 then -2 else if x=2 ∧ y=6 then 2 else if x=2 ∧ y=7 then 4 else if x=3 ∧ y=3 then -3 else if x=3 ∧ y=5 then 2 else if x=3 ∧ y=6 then -2 else if x=5 ∧ y=5 then -3 else if x=5 ∧ y=6 then 6 else if x=6 ∧ y=7 then 11 else 0), 7, by decide +kernel⟩),
  exclusion (p:=cubic ((-2, 2, 1):Triple)) (c:=quadratic ((-1, 2, 0):Triple)) (d:=quadratic ((0, 0, 1):Triple))
    ⟨5,3,2⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=7 then 1 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=6 then 1 else 0), 7, by decide +kernel⟩),
  exclusion (p:=cubic ((-2, 2, 1):Triple)) (c:=quadratic ((-1, 2, 0):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨4,3,2⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=7 then 1 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=6 then 1 else if x=6 ∧ y=7 then 1 else 0), 7, by decide +kernel⟩),
  trivial⟩

end Letac.Rolls
