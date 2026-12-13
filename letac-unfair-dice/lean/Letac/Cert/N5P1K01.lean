module

public import Letac.Systems
-- Bound concurrent certificate checks on a clean build.
import Letac.Cert.N5P3K01

@[expose] public section
namespace Letac.Packed
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000

private def treeN5P1K01 : Tree :=
  .leaf 24581

theorem okN5P1K01 : impossible 5 1 [0] :=
  certified _ _ _ treeN5P1K01 (by decide +kernel)

private def treeN5P1K02 : Tree :=
  .leaf 24581

theorem okN5P1K02 : impossible 5 1 [1] :=
  certified _ _ _ treeN5P1K02 (by decide +kernel)


end Letac.Packed
