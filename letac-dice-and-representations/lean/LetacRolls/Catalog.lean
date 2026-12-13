module

public import LetacRolls.Long00
public import LetacRolls.Long01
public import LetacRolls.Long02
public import LetacRolls.Long03
public import LetacRolls.Long04
public import LetacRolls.Long05
public import LetacRolls.Long06
public import LetacRolls.Long07
public import LetacRolls.Long08
public import LetacRolls.Long09
public import LetacRolls.Long10
public import LetacRolls.Long11
public import LetacRolls.Long12

@[expose] public section
namespace Letac.Rolls
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def rejected : List Palette := long00 ++ long01 ++ long02 ++ long03 ++ long04 ++ long05 ++ long06 ++ long07 ++ long08 ++ long09 ++ long10 ++ long11 ++ long12
def remaining : List Palette := [
  ((-3, 5, -2), (-1, 2, 0), (1, -2, 1)),
  ((-2, 1, 2), (-1, 1, 1), (0, 0, 1)),
  ((-2, 4, -2), (-1, 2, 0), (1, -2, 1)),
  ((-1, 0, 1), (-1, 0, 2), (0, 0, 1)),
  ((-1, 0, 1), (-1, 0, 2), (1, -1, 1)),
  ((-1, 0, 1), (-1, 2, 0), (0, 0, 1)),
  ((-1, 0, 1), (0, 0, 1), (0, 1, -1)),
  ((-1, 1, 0), (-1, 2, 0), (0, 0, 1)),
  ((-1, 1, 0), (-1, 2, 0), (1, -2, 1)),
  ((-1, 1, 0), (0, 0, 1), (1, 0, -2)),
  ((-1, 1, 1), (-1, 2, 0), (0, 0, 1)),
  ((-1, 1, 1), (-1, 2, 0), (1, -1, 1)),
  ((-1, 1, 1), (0, 0, 1), (0, 1, -1)),
  ((-1, 1, 1), (0, 0, 1), (1, -1, -1)),
  ((-1, 1, 2), (0, 0, 1), (1, -1, -1)),
  ((-1, 2, -1), (-1, 2, 0), (0, 0, 1)),
  ((-1, 2, -1), (-1, 2, 0), (1, -1, 1)),
  ((-1, 2, -1), (-1, 2, 0), (2, -3, 1)),
  ((-1, 2, -1), (0, 0, 1), (0, 1, -1)),
  ((-1, 2, -1), (0, 0, 1), (1, -1, -1)),
  ((-1, 2, -1), (0, 1, 0), (1, -2, 1)),
  ((-1, 2, -1), (0, 1, -1), (1, -2, 1)),
  ((-1, 2, 0), (-1, 3, 0), (0, 0, 1)),
  ((-1, 2, 0), (0, 0, 1), (0, 1, 0)),
  ((-1, 2, 0), (0, 0, 1), (0, 1, -1)),
  ((-1, 2, 0), (0, 0, 1), (1, -1, -1)),
  ((-1, 2, 0), (0, 0, 1), (1, 0, -2)),
  ((-1, 2, 0), (0, 0, 1), (1, 0, -1)),
  ((-1, 3, -2), (-1, 3, -1), (1, -2, 1)),
  ((-1, 3, -2), (-1, 4, -2), (1, -2, 1)),
  ((-1, 3, -2), (0, 1, 0), (1, -2, 1)),
  ((-1, 3, -2), (0, 2, -1), (1, -2, 1)),
  ((-1, 3, -1), (0, 1, 0), (1, -1, 1)),
  ((-1, 3, -1), (0, 1, -1), (1, -1, 1)),
  ((-1, 4, -3), (0, 2, -1), (1, -2, 1)),
  ((-1, 5, -4), (0, 2, -1), (1, -2, 1))]
def catalog : List Palette := rejected ++ remaining

theorem size : catalog.Nodup ∧ catalog.length=159 ∧ rejected.length=123 := by decide +kernel

theorem rejection : ∀ x ∈ rejected, blocked x := by
  intro x hx
  simp only [rejected,List.append_assoc,List.mem_append] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact batch_ok long00_ok _ h
  · exact batch_ok long01_ok _ h
  · exact batch_ok long02_ok _ h
  · exact batch_ok long03_ok _ h
  · exact batch_ok long04_ok _ h
  · exact batch_ok long05_ok _ h
  · exact batch_ok long06_ok _ h
  · exact batch_ok long07_ok _ h
  · exact batch_ok long08_ok _ h
  · exact batch_ok long09_ok _ h
  · exact batch_ok long10_ok _ h
  · exact batch_ok long11_ok _ h
  · exact batch_ok long12_ok _ h

end Letac.Rolls
