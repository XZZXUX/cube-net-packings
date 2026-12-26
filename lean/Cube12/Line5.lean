import Cube12.Checker

namespace Cube12

private def layout_2_5 : Row :=
  ⟨[(88,0,1), (88,0,2), (88,0,4), (88,1,2), (88,1,4)],
     [(88,0,0), (88,0,3), (88,1,0), (88,1,1), (88,1,3)],
     [(49,0,0), (49,2,0), (49,4,0), (9,0,3), (9,3,3)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_2_5 : Line 2 5 10 := by
  apply one_direction layout_2_5
  decide +kernel

private def layout_3_5 : Row :=
  ⟨[(24,0,0), (88,0,2), (88,0,3)],
     [(88,0,4), (88,1,0), (88,1,4), (88,2,0), (88,2,1),
      (88,2,3), (88,2,4)],
     [(49,5,0), (49,1,0), (49,3,0), (11,3,4), (11,0,4)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_3_5 : Line 3 5 9 := by
  apply one_direction layout_3_5
  decide +kernel

private def layout_4_5 : Row :=
  ⟨[(49,0,0), (32,0,1), (88,0,3), (88,0,4), (88,3,4)],
     [(88,2,0), (88,2,3), (88,3,0), (88,3,1), (88,3,3)],
     [(49,6,0), (49,2,0), (49,4,0), (9,5,3), (9,2,3)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_4_5 : Line 4 5 8 := by
  apply one_direction layout_4_5
  decide +kernel

private def layout_5_5 : Row :=
  ⟨[(24,0,0), (11,0,4), (88,0,2), (88,0,3)],
     [(25,1,0), (88,3,0), (88,3,4), (88,4,0), (88,4,2),
      (88,4,4)],
     [(49,1,0), (49,3,0), (49,5,0), (11,3,4), (11,6,4)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_5_5 : Line 5 5 7 := by
  apply one_direction layout_5_5
  decide +kernel

private def layout_6_5 : Row :=
  ⟨[(49,0,0), (32,0,1), (88,0,3), (88,0,4), (88,3,4)],
     [(25,2,0), (44,5,2), (88,4,0), (88,5,0), (88,5,4)],
     [(49,2,0), (49,4,0), (49,6,0), (9,2,3), (9,5,3)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_6_5 : Line 6 5 6 := by
  apply one_direction layout_6_5
  decide +kernel

private def layout_7_5 : Row :=
  ⟨[(49,0,0), (32,0,1), (88,0,3), (88,0,4), (88,3,4)],
     [(25,2,0), (10,5,4), (88,2,3), (88,3,3), (88,4,0),
      (88,4,3), (88,4,4), (88,5,0), (88,6,3), (88,6,4)],
     [(49,2,0), (49,4,0), (49,6,0), (9,2,3), (9,5,3)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_7_5 : Line 7 5 11 := by
  apply one_direction layout_7_5
  decide +kernel

end Cube12
