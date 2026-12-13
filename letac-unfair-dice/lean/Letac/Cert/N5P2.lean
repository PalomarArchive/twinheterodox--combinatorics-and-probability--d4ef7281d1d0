module

public import Letac.Cert.N5P2K01
public import Letac.Cert.N5P2K03
public import Letac.Cert.N5P2K04
public import Letac.Cert.N5P2K05
public import Letac.Cert.N5P2K06
public import Letac.Cert.N5P2K07
public import Letac.Cert.N5P2K08
public import Letac.Cert.N5P2K09
public import Letac.Cert.N5P2K10
public import Letac.Cert.N5P2K11
public import Letac.Cert.N5P2K12
public import Letac.Cert.N5P2K13
public import Letac.Cert.N5P2K14
public import Letac.Cert.N5P2K16
public import Letac.Cert.N5P2K17
public import Letac.Cert.N5P2K18
public import Letac.Cert.N5P2K19
public import Letac.Cert.N5P2K20
public import Letac.Cert.N5P2K21
public import Letac.Cert.N5P2K24
public import Letac.Cert.N5P2K25

@[expose] public section
namespace Letac.Packed

theorem allN5P2 : ∀ K ∈ choices 5, impossible 5 2 K := by
  change ∀ K ∈ [[0], [1], [0, 1], [2], [0, 2], [1, 2], [0, 1, 2], [3], [0, 3], [1, 3], [0, 1, 3], [2, 3], [0, 2, 3], [1, 2, 3], [0, 1, 2, 3], [4], [0, 4], [1, 4], [0, 1, 4], [2, 4], [0, 2, 4], [1, 2, 4], [0, 1, 2, 4], [3, 4], [0, 3, 4], [1, 3, 4], [0, 1, 3, 4], [2, 3, 4], [0, 2, 3, 4], [1, 2, 3, 4], [0, 1, 2, 3, 4]], impossible 5 2 K
  intro K hK
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hK
  rcases hK with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact okN5P2K01
  · exact okN5P2K02
  · exact okN5P2K03
  · exact okN5P2K04
  · exact okN5P2K05
  · exact okN5P2K06
  · exact okN5P2K07
  · exact okN5P2K08
  · exact okN5P2K09
  · exact okN5P2K10
  · exact okN5P2K11
  · exact okN5P2K12
  · exact okN5P2K13
  · exact okN5P2K14
  · exact okN5P2K15
  · exact okN5P2K16
  · exact okN5P2K17
  · exact okN5P2K18
  · exact okN5P2K19
  · exact okN5P2K20
  · exact okN5P2K21
  · exact okN5P2K22
  · exact okN5P2K23
  · exact okN5P2K24
  · exact okN5P2K25
  · exact okN5P2K26
  · exact okN5P2K27
  · exact okN5P2K28
  · exact okN5P2K29
  · exact okN5P2K30
  · exact okN5P2K31

end Letac.Packed
