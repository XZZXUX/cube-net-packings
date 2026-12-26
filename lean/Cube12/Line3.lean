import Cube12.Checker

namespace Cube12

private def layout_2_3 : Row :=
  ⟨[(88,0,1), (88,0,2), (88,1,2)],
     [(88,0,0), (88,1,0), (88,1,1)],
     [(49,0,0), (49,2,0), (49,4,0)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_2_3 : Line 2 3 6 := by
  apply one_direction layout_2_3
  decide +kernel

private def layout_3_3 : Row :=
  ⟨[(88,0,1), (88,0,2), (88,1,2)],
     [(88,0,0), (88,1,0), (88,1,1), (88,2,0), (88,2,1),
      (88,2,2)],
     [(49,0,0), (49,2,0), (49,4,0)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_3_3 : Line 3 3 9 := by
  apply one_direction layout_3_3
  decide +kernel

private def layout_4_3 : Row :=
  ⟨[(88,0,0), (88,0,1), (88,0,2), (88,1,1), (88,1,2),
      (88,2,2)],
     [(88,1,0), (88,2,0), (88,2,1), (88,3,0), (88,3,1),
      (88,3,2)],
     [(49,1,0), (49,3,0), (49,5,0)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_4_3 : Line 4 3 12 := by
  apply one_direction layout_4_3
  decide +kernel

private def layout_5_3 : Row :=
  ⟨[(88,0,0), (88,0,1), (88,0,2), (88,1,1), (88,1,2),
      (88,2,2)],
     [(25,1,0), (88,3,0), (88,4,0), (88,4,2)],
     [(49,1,0), (49,3,0), (49,5,0)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_5_3 : Line 5 3 9 := by
  apply one_direction layout_5_3
  decide +kernel

private def layout_6_3 : Row :=
  ⟨[(39,3,2), (88,0,2), (88,1,0), (88,1,2)],
     [(25,2,0), (88,4,0), (88,5,0), (88,5,2)],
     [(49,2,0), (49,4,0), (49,6,0)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_6_3 : Line 6 3 6 := by
  apply one_direction layout_6_3
  decide +kernel

private def layout_7_3 : Row :=
  ⟨[(39,3,2), (88,0,2), (88,1,0), (88,1,2)],
     [(25,2,0), (88,4,0), (88,5,0), (88,5,2), (88,6,0),
      (88,6,1), (88,6,2)],
     [(49,2,0), (49,4,0), (49,6,0)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_7_3 : Line 7 3 9 := by
  apply one_direction layout_7_3
  decide +kernel

end Cube12
