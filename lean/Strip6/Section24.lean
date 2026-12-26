import Strip6.Records

namespace Strip6

/-! Closure and nontermination for rows 36864 through 38263 inclusive. -/

set_option maxHeartbeats 6000000 in
private theorem checked36864 : ValidFor table 38264 36864 128 := by
  apply chunk_sound 0x460dc81000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem checked36992 : ValidFor table 38264 36992 128 := by
  apply chunk_sound 0x0
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem checked37120 : ValidFor table 38264 37120 128 := by
  apply chunk_sound 0x0
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem checked37248 : ValidFor table 38264 37248 128 := by
  apply chunk_sound 0x0
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem checked37376 : ValidFor table 38264 37376 128 := by
  apply chunk_sound 0x0
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem checked37504 : ValidFor table 38264 37504 128 := by
  apply chunk_sound 0x37f50418a61282000fbeaa0400000007006702000000000000000000000000000000000000000fb0f0040
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem checked37632 : ValidFor table 38264 37632 128 := by
  apply chunk_sound 0x453214100000000000000000000000000000001a6bda080e9fcf040000000000000000000000000000000000000000000000
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem checked37760 : ValidFor table 38264 37760 128 := by
  apply chunk_sound 0x3ec4c01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem checked37888 : ValidFor table 38264 37888 128 := by
  apply chunk_sound 0x1a715a08000000000003809b810000000000000000000000000000000000000000000000000000000000000006c27382000000000000000000000000d37cd04000000000000000000000000000000000069b868200000000003805b81000000000000000000000000
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem checked38016 : ValidFor table 38264 38016 128 := by
  apply chunk_sound 0x0
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem checked38144 : ValidFor table 38264 38144 120 := by
  apply chunk_sound 0x0
  decide +kernel

theorem span24 : ValidFor table 38264 36864 1400 :=
  (ValidFor.combine (ValidFor.combine (ValidFor.combine checked36864 checked36992) (ValidFor.combine checked37120 (ValidFor.combine checked37248 checked37376))) (ValidFor.combine (ValidFor.combine checked37504 (ValidFor.combine checked37632 checked37760)) (ValidFor.combine checked37888 (ValidFor.combine checked38016 checked38144))))

end Strip6
