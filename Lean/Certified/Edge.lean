import Certified.Intervals.BandProof
import Plans.Words
import Plans.Bands

/-! The complete local edge theorem, with all finite evaluations
reduced by the kernel against the checked lists and subdivisions. -/
namespace Disk123.Certified
theorem edge_law : Power.EdgeLaw :=
  Catalog.edge_law Catalog.all_requests Catalog.all_bands
end Disk123.Certified
