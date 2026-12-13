module

public import Letac.Systems
-- Bound concurrent certificate checks on a clean build.
import Letac.Cert.N5P4K16

@[expose] public section
namespace Letac.Packed
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000

private def treeN5P3K08 : Tree :=
  .leaf 24581

theorem okN5P3K08 : impossible 5 3 [3] :=
  certified _ _ _ treeN5P3K08 (by decide +kernel)


end Letac.Packed
