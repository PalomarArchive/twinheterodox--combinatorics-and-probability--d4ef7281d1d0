module

public import Letac.Cert.N5P1K01
public import Letac.Cert.N5P1K03
public import Letac.Cert.N5P1K04
public import Letac.Cert.N5P1K05
public import Letac.Cert.N5P1K06
public import Letac.Cert.N5P1K07
public import Letac.Cert.N5P1K08
public import Letac.Cert.N5P1K09
public import Letac.Cert.N5P1K10
public import Letac.Cert.N5P1K11
public import Letac.Cert.N5P1K12
public import Letac.Cert.N5P1K13
public import Letac.Cert.N5P1K16
public import Letac.Cert.N5P1K17
public import Letac.Cert.N5P1K18
public import Letac.Cert.N5P1K19
public import Letac.Cert.N5P1K20
public import Letac.Cert.N5P1K21
public import Letac.Cert.N5P1K24
public import Letac.Cert.N5P1K28

@[expose] public section
namespace Letac.Packed

theorem allN5P1 : ∀ K ∈ choices 5, impossible 5 1 K := by
  change ∀ K ∈ [[0], [1], [0, 1], [2], [0, 2], [1, 2], [0, 1, 2], [3], [0, 3], [1, 3], [0, 1, 3], [2, 3], [0, 2, 3], [1, 2, 3], [0, 1, 2, 3], [4], [0, 4], [1, 4], [0, 1, 4], [2, 4], [0, 2, 4], [1, 2, 4], [0, 1, 2, 4], [3, 4], [0, 3, 4], [1, 3, 4], [0, 1, 3, 4], [2, 3, 4], [0, 2, 3, 4], [1, 2, 3, 4], [0, 1, 2, 3, 4]], impossible 5 1 K
  intro K hK
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hK
  rcases hK with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact okN5P1K01
  · exact okN5P1K02
  · exact okN5P1K03
  · exact okN5P1K04
  · exact okN5P1K05
  · exact okN5P1K06
  · exact okN5P1K07
  · exact okN5P1K08
  · exact okN5P1K09
  · exact okN5P1K10
  · exact okN5P1K11
  · exact okN5P1K12
  · exact okN5P1K13
  · exact okN5P1K14
  · exact okN5P1K15
  · exact okN5P1K16
  · exact okN5P1K17
  · exact okN5P1K18
  · exact okN5P1K19
  · exact okN5P1K20
  · exact okN5P1K21
  · exact okN5P1K22
  · exact okN5P1K23
  · exact okN5P1K24
  · exact okN5P1K25
  · exact okN5P1K26
  · exact okN5P1K27
  · exact okN5P1K28
  · exact okN5P1K29
  · exact okN5P1K30
  · exact okN5P1K31

end Letac.Packed
