import Certified.Triangles.Mirror
import Plans.Long

/-! The entire area inequality, including all long triangles, with
no external numerical hypotheses or native evaluation. -/
namespace Disk123.Certified
open Guided
theorem long_area : Power.LongArea :=
  Guided.from_orbits (establish cover111) (establish cover112) (establish cover113)
    (establish cover122) (establish cover123) (establish cover133)
    (establish cover222) (establish cover223) (establish cover233) (establish cover333)
end Disk123.Certified
