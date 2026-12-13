import Disk123.Long.Orbits
import Computed.LongTests

/-! Complete long-side estimate using native evaluation of the eleven
closed Boolean expressions in LongTests. -/
namespace Disk123.Computed

theorem long_area : Power.LongArea :=
  Fixed.Region.from_orbits type111 type112 type113 type122 type123 type132
    type133 type222 type223 type233 type333

theorem maximum_of_edge (h : Power.EdgeLaw) :
    IsGreatest {δ | ∃ P : Set Disk, IsPacking P ∧ density P = δ} (7 * Real.pi / 24) :=
  Power.maximum long_area h

end Disk123.Computed
