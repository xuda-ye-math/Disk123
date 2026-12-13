import Disk123.Long.Check

/-! This module contains the only native evaluations for the local
triangle calculation. Every cyclic orbit is checked separately. -/
namespace Disk123.Computed
open Disk123.Fixed.Region

theorem type111 : test 0 0 0 := by native_decide
theorem type112 : test 0 0 1 := by native_decide
theorem type113 : test 0 0 2 := by native_decide
theorem type122 : test 0 1 1 := by native_decide
theorem type123 : test 0 1 2 := by native_decide
theorem type132 : test 0 2 1 := by native_decide
theorem type133 : test 0 2 2 := by native_decide
theorem type222 : test 1 1 1 := by native_decide
theorem type223 : test 1 1 2 := by native_decide
theorem type233 : test 1 2 2 := by native_decide
theorem type333 : test 2 2 2 := by native_decide

end Disk123.Computed
