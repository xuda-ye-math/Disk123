import Disk123.Edges.Eval

/-! Single closed numerical assertion for all marked words and gaps. -/
namespace Disk123.Computed
theorem edge_test : Fan.check Word.generated = true := by native_decide
end Disk123.Computed
