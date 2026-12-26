import Cube12.Checker

namespace Cube12

private def layout_2_4 : Row :=
  ⟨[(88,0,2), (88,0,3)],
     [(88,0,0), (88,0,1), (88,1,0), (88,1,1), (88,1,2),
      (88,1,3)],
     [(32,0,0), (38,3,3), (32,3,0), (38,6,3)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_2_4 : Line 2 4 8 := by
  apply one_direction layout_2_4
  decide +kernel

private def layout_3_4 : Row :=
  ⟨[(88,0,2), (88,0,3)],
     [(16,0,0), (88,1,0), (88,2,0), (88,2,2), (88,2,3)],
     [(32,0,0), (38,3,3), (32,3,0), (38,6,3)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_3_4 : Line 3 4 6 := by
  apply one_direction layout_3_4
  decide +kernel

private def layout_4_4 : Row :=
  ⟨[(88,0,0), (88,0,1), (88,0,2), (88,0,3), (88,1,2),
      (88,1,3)],
     [(16,1,0), (88,2,0), (88,3,0), (88,3,2), (88,3,3)],
     [(32,1,0), (38,4,3), (32,4,0), (38,7,3)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_4_4 : Line 4 4 10 := by
  apply one_direction layout_4_4
  decide +kernel

private def layout_5_4 : Row :=
  ⟨[(88,0,0), (88,0,1), (88,0,2), (88,0,3), (88,1,2),
      (88,1,3)],
     [(32,1,0), (38,4,3), (88,4,0), (88,4,1)],
     [(32,1,0), (38,4,3), (32,4,0), (38,7,3)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_5_4 : Line 5 4 8 := by
  apply one_direction layout_5_4
  decide +kernel

private def layout_6_4 : Row :=
  ⟨[(24,0,0), (88,0,2), (88,0,3), (88,1,0), (88,2,3)],
     [(32,2,0), (38,5,3), (88,5,0), (88,5,1)],
     [(32,2,0), (38,5,3), (32,5,0), (38,8,3)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_6_4 : Line 6 4 6 := by
  apply one_direction layout_6_4
  decide +kernel

private def layout_7_4 : Row :=
  ⟨[(24,0,0), (88,0,2), (88,0,3), (88,1,0), (88,2,3)],
     [(16,2,0), (1,4,0), (88,3,0), (88,4,2), (88,4,3),
      (88,6,1), (88,6,2), (88,6,3)],
     [(32,2,0), (38,5,3), (32,5,0), (38,8,3)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_7_4 : Line 7 4 10 := by
  apply one_direction layout_7_4
  decide +kernel

end Cube12
