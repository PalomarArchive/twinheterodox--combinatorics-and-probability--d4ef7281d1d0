module

public import LetacRolls.Palette

@[expose] public section
namespace Letac.Rolls
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def long01 : List Palette := [
  ((-2, 2, 2), (-1, 2, 1), (0, 0, 1)),
  ((-2, 3, -1), (-1, 2, 0), (0, 0, 1)),
  ((-2, 3, -1), (-1, 2, 0), (1, -1, 1)),
  ((-2, 3, -1), (-1, 2, 0), (2, -3, 1)),
  ((-2, 3, 0), (-1, 2, 0), (0, 0, 1)),
  ((-2, 4, -2), (-1, 2, 0), (1, -1, 1)),
  ((-2, 4, -1), (-1, 2, 0), (1, -1, 1)),
  ((-2, 5, -3), (-1, 2, 0), (2, -3, 1)),
  ((-2, 5, -3), (-1, 3, -1), (1, -2, 1)),
  ((-2, 6, -4), (-1, 4, -2), (1, -2, 1))]

theorem long01_ok : batch long01 :=
  ⟨exclusion (p:=cubic ((-2, 2, 2):Triple)) (c:=quadratic ((-1, 2, 1):Triple)) (d:=quadratic ((0, 0, 1):Triple))
    ⟨4,2,1⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=5 then 1 else if x=2 ∧ y=6 then 1 else 0), 6, by decide +kernel⟩),
  exclusion (p:=cubic ((-2, 3, -1):Triple)) (c:=quadratic ((-1, 2, 0):Triple)) (d:=quadratic ((0, 0, 1):Triple))
    ⟨4,3,2⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=7 then 1 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=6 then 1 else 0), 7, by decide +kernel⟩),
  exclusion (p:=cubic ((-2, 3, -1):Triple)) (c:=quadratic ((-1, 2, 0):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨4,3,2⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=7 then 1 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=6 then 1 else 0), 7, by decide +kernel⟩),
  exclusion (p:=cubic ((-2, 3, -1):Triple)) (c:=quadratic ((-1, 2, 0):Triple)) (d:=quadratic ((2, -3, 1):Triple))
    ⟨4,3,2⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=7 then 1 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=6 then 1 else if x=6 ∧ y=7 then 1 else 0), 7, by decide +kernel⟩),
  exclusion (p:=cubic ((-2, 3, 0):Triple)) (c:=quadratic ((-1, 2, 0):Triple)) (d:=quadratic ((0, 0, 1):Triple))
    ⟨5,3,2⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=1 ∧ y=7 then -1 else if x=2 ∧ y=7 then 1 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=6 then 1 else 0), 7, by decide +kernel⟩),
  exclusion (p:=cubic ((-2, 4, -2):Triple)) (c:=quadratic ((-1, 2, 0):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨4,3,2⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=7 then 1 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=6 then 1 else 0), 7, by decide +kernel⟩),
  exclusion (p:=cubic ((-2, 4, -1):Triple)) (c:=quadratic ((-1, 2, 0):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨5,3,2⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=1 ∧ y=7 then -1 else if x=2 ∧ y=7 then 1 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=6 then 1 else 0), 7, by decide +kernel⟩),
  exclusion (p:=cubic ((-2, 5, -3):Triple)) (c:=quadratic ((-1, 2, 0):Triple)) (d:=quadratic ((2, -3, 1):Triple))
    ⟨5,3,2⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=1 ∧ y=7 then -1 else if x=2 ∧ y=7 then 1 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=6 then 1 else 0), 7, by decide +kernel⟩),
  exclusion (p:=cubic ((-2, 5, -3):Triple)) (c:=quadratic ((-1, 3, -1):Triple)) (d:=quadratic ((1, -2, 1):Triple))
    ⟨7,4,3⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=5 then -1 else if x=6 then -3 else if x=7 then -2 else 0)
      (fun x y ↦ if x=1 ∧ y=4 then 1 else if x=2 ∧ y=5 then -2 else if x=2 ∧ y=7 then 2 else if x=3 ∧ y=3 then -1 else if x=3 ∧ y=4 then -1 else if x=3 ∧ y=5 then 2 else if x=3 ∧ y=7 then -2 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=6 then 1 else if x=6 ∧ y=7 then 5 else if x=7 ∧ y=7 then -5 else 0), 8, by decide +kernel⟩),
  exclusion (p:=cubic ((-2, 6, -4):Triple)) (c:=quadratic ((-1, 4, -2):Triple)) (d:=quadratic ((1, -2, 1):Triple))
    ⟨6,3,2⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=7 then -1 else 0)
      (fun x y ↦ if x=3 ∧ y=5 then 1 else if x=4 ∧ y=7 then 1 else if x=6 ∧ y=7 then 1 else 0), 5, by decide +kernel⟩),
  trivial⟩

end Letac.Rolls
