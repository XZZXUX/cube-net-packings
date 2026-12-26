import Cube12.Checker

namespace Cube12

private def layout_7_7 : Row :=
  ⟨[(8,0,0), (32,1,0), (39,3,6), (88,0,3), (88,0,6),
      (88,1,6)],
     [(38,4,3), (48,4,0), (30,6,6), (49,2,4), (88,5,0),
      (88,6,0), (88,6,1), (88,6,4)],
     [(38,4,3), (32,4,0), (38,7,3), (32,7,0), (49,2,4),
      (49,4,4), (49,6,4)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_7_7 : Line 7 7 7 := by
  apply one_direction layout_7_7
  decide +kernel

end Cube12
