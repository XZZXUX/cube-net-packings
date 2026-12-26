import Cube12.Checker

namespace Cube12

private def layout_2_2 : Row :=
  ⟨[(88,0,1), (88,1,1)],
     [(88,0,0), (88,1,0)],
     [(9,0,0), (9,3,0)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_2_2 : Line 2 2 4 := by
  apply one_direction layout_2_2
  decide +kernel

private def layout_3_2 : Row :=
  ⟨[(88,0,1), (88,1,1)],
     [(88,0,0), (88,1,0), (88,2,0), (88,2,1)],
     [(9,0,0), (9,3,0)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_3_2 : Line 3 2 6 := by
  apply one_direction layout_3_2
  decide +kernel

private def layout_4_2 : Row :=
  ⟨[(88,0,0), (88,0,1), (88,1,1), (88,2,1)],
     [(88,1,0), (88,2,0), (88,3,0), (88,3,1)],
     [(9,1,0), (9,4,0)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_4_2 : Line 4 2 8 := by
  apply one_direction layout_4_2
  decide +kernel

private def layout_5_2 : Row :=
  ⟨[(88,0,0), (88,0,1), (88,1,1), (88,2,1)],
     [(88,1,0), (88,2,0), (88,3,0), (88,3,1), (88,4,0),
      (88,4,1)],
     [(9,1,0), (9,4,0)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_5_2 : Line 5 2 10 := by
  apply one_direction layout_5_2
  decide +kernel

private def layout_6_2 : Row :=
  ⟨[(88,0,0), (88,0,1), (88,1,0), (88,1,1), (88,2,1),
      (88,3,1)],
     [(88,2,0), (88,3,0), (88,4,0), (88,4,1), (88,5,0),
      (88,5,1)],
     [(9,2,0), (9,5,0)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_6_2 : Line 6 2 12 := by
  apply one_direction layout_6_2
  decide +kernel

private def layout_7_2 : Row :=
  ⟨[(88,0,0), (88,0,1), (88,1,0), (88,1,1), (88,2,1),
      (88,3,1)],
     [(9,2,0), (88,5,0), (88,6,0)],
     [(9,2,0), (9,5,0)]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_7_2 : Line 7 2 8 := by
  apply one_direction layout_7_2
  decide +kernel

end Cube12
