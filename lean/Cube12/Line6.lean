import Cube12.Checker

namespace Cube12

private def layout_2_6 : Row :=
  ⟨[(88,0,2), (88,0,3), (88,0,5), (88,1,5)],
     [(88,0,0), (88,0,1), (88,0,4), (88,1,0), (88,1,1),
      (88,1,2), (88,1,3), (88,1,4)],
     [(32,0,0), (38,3,3), (32,3,0), (38,6,3), (9,0,4),
      (9,3,4)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_2_6 : Line 2 6 12 := by
  apply one_direction layout_2_6
  decide +kernel

private def layout_3_6 : Row :=
  ⟨[(88,0,2), (88,0,3), (88,0,5), (88,1,5)],
     [(16,0,0), (88,0,4), (88,1,0), (88,1,4), (88,2,0),
      (88,2,2), (88,2,3), (88,2,4), (88,2,5)],
     [(32,0,0), (38,3,3), (32,3,0), (38,6,3), (9,0,4),
      (9,3,4)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_3_6 : Line 3 6 12 := by
  apply one_direction layout_3_6
  decide +kernel

private def layout_4_6 : Row :=
  ⟨[(8,0,0), (88,0,3), (88,0,4), (88,0,5), (88,1,5),
      (88,2,5), (88,3,5)],
     [(16,1,0), (88,2,0), (88,2,4), (88,3,0), (88,3,2),
      (88,3,3), (88,3,4)],
     [(32,1,0), (38,4,3), (32,4,0), (38,7,3), (9,5,4),
      (9,2,4)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_4_6 : Line 4 6 12 := by
  apply one_direction layout_4_6
  decide +kernel

private def layout_5_6 : Row :=
  ⟨[(8,0,0), (88,0,3), (88,0,4), (88,0,5), (88,1,5),
      (88,2,5), (88,3,5)],
     [(16,1,0), (10,3,4), (88,2,0), (88,2,4), (88,3,0),
      (88,4,3), (88,4,4), (88,4,5)],
     [(32,1,0), (38,4,3), (32,4,0), (38,7,3), (9,5,4),
      (9,2,4)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_5_6 : Line 5 6 12 := by
  apply one_direction layout_5_6
  decide +kernel

private def layout_6_6 : Row :=
  ⟨[(48,0,0), (32,0,2), (88,0,4), (88,0,5), (88,1,0),
      (88,3,5)],
     [(16,2,0), (10,4,4), (88,2,4), (88,3,0), (88,3,4),
      (88,4,0), (88,4,5), (88,5,3), (88,5,4), (88,5,5)],
     [(32,2,0), (38,5,3), (32,5,0), (38,8,3), (9,2,4),
      (9,5,4)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_6_6 : Line 6 6 12 := by
  apply one_direction layout_6_6
  decide +kernel

private def layout_7_6 : Row :=
  ⟨[(48,0,0), (32,0,2), (88,0,4), (88,0,5), (88,1,0),
      (88,3,5)],
     [(16,2,0), (1,4,0), (74,3,5), (88,2,4), (88,3,0),
      (88,5,5), (88,6,1), (88,6,2), (88,6,3), (88,6,4),
      (88,6,5)],
     [(32,2,0), (38,5,3), (32,5,0), (38,8,3), (9,2,4),
      (9,5,4)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_7_6 : Line 7 6 12 := by
  apply one_direction layout_7_6
  decide +kernel

end Cube12
