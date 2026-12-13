module

public import Letac.Cert.N5P3K01
public import Letac.Cert.N5P3K03
public import Letac.Cert.N5P3K04
public import Letac.Cert.N5P3K05
public import Letac.Cert.N5P3K06
public import Letac.Cert.N5P3K07
public import Letac.Cert.N5P3K08
public import Letac.Cert.N5P3K09
public import Letac.Cert.N5P3K10
public import Letac.Cert.N5P3K11
public import Letac.Cert.N5P3K12
public import Letac.Cert.N5P3K13
public import Letac.Cert.N5P3K14
public import Letac.Cert.N5P3K15
public import Letac.Cert.N5P3K16
public import Letac.Cert.N5P3K17
public import Letac.Cert.N5P3K18
public import Letac.Cert.N5P3K19
public import Letac.Cert.N5P3K20
public import Letac.Cert.N5P3K21
public import Letac.Cert.N5P3K24
public import Letac.Cert.N5P3K25

@[expose] public section
namespace Letac.Packed

theorem allN5P3 : ∀ K ∈ choices 5, impossible 5 3 K := by
  change ∀ K ∈ [[0], [1], [0, 1], [2], [0, 2], [1, 2], [0, 1, 2], [3], [0, 3], [1, 3], [0, 1, 3], [2, 3], [0, 2, 3], [1, 2, 3], [0, 1, 2, 3], [4], [0, 4], [1, 4], [0, 1, 4], [2, 4], [0, 2, 4], [1, 2, 4], [0, 1, 2, 4], [3, 4], [0, 3, 4], [1, 3, 4], [0, 1, 3, 4], [2, 3, 4], [0, 2, 3, 4], [1, 2, 3, 4], [0, 1, 2, 3, 4]], impossible 5 3 K
  intro K hK
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hK
  rcases hK with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact okN5P3K01
  · exact okN5P3K02
  · exact okN5P3K03
  · exact okN5P3K04
  · exact okN5P3K05
  · exact okN5P3K06
  · exact okN5P3K07
  · exact okN5P3K08
  · exact okN5P3K09
  · exact okN5P3K10
  · exact okN5P3K11
  · exact okN5P3K12
  · exact okN5P3K13
  · exact okN5P3K14
  · exact okN5P3K15
  · exact okN5P3K16
  · exact okN5P3K17
  · exact okN5P3K18
  · exact okN5P3K19
  · exact okN5P3K20
  · exact okN5P3K21
  · exact okN5P3K22
  · exact okN5P3K23
  · exact okN5P3K24
  · exact okN5P3K25
  · exact okN5P3K26
  · exact okN5P3K27
  · exact okN5P3K28
  · exact okN5P3K29
  · exact okN5P3K30
  · exact okN5P3K31

end Letac.Packed
