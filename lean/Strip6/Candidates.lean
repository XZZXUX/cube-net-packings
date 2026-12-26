import Strip6.Orient

namespace Strip6

/-! Short lists of legal masks, checked against the eleven input shapes. -/

private def col0 : List ℕ := [
  5057, 532615, 34091073, 1799, 532929, 9091, 549057, 17283,
  1581249, 33667, 1073283, 49601, 9153, 532867, 1073345, 49539,
  17345, 548995, 33729, 1581187 ]

set_option maxHeartbeats 1500000 in
private lemma gen0 : generated 0 = col0 := by decide +kernel

private def col1 : List ℕ := [
  5057, 532615, 921665, 34091073, 1799, 8525889, 532929, 9091,
  145473, 6593, 538689, 549057, 17283, 137409, 536673, 24801,
  1581249, 33667, 137283, 1073283, 49601, 9153, 532867, 2529,
  405569, 266339, 792641, 1073345, 49539, 17345, 548995, 397505,
  268355, 16865, 790625, 33729, 1581187, 397379, 266465, 4577,
  276545, 274529, 8673, 268481 ]

set_option maxHeartbeats 1500000 in
private lemma gen1 : generated 1 = col1 := by decide +kernel

private def col2 : List ℕ := [
  5057, 532615, 921665, 34091073, 8525889, 119, 532929, 9091,
  145473, 6593, 133233, 4211, 538689, 12401, 549057, 17283,
  137409, 3297, 134241, 2163, 536673, 24801, 1581249, 33667,
  137283, 198753, 1139, 1073283, 49601, 9153, 532867, 2529,
  405569, 266339, 8433, 792641, 1073345, 49539, 68705, 3171,
  17345, 548995, 1265, 397505, 268355, 16865, 790625, 33729,
  1581187, 397379, 266465, 4577, 276545, 4337, 274529, 8673,
  268481, 2289 ]

set_option maxHeartbeats 1500000 in
private lemma gen2 : generated 2 = col2 := by decide +kernel

private def col3 : List ℕ := [
  532615, 921665, 4217, 34091073, 8525889, 119, 532929, 145473,
  6593, 133233, 4211, 538689, 12401, 549057, 137409, 3297,
  134241, 2163, 536673, 24801, 1581249, 137283, 1649, 198753,
  1139, 1073283, 532867, 2529, 405569, 2169, 266339, 8433,
  792641, 1073345, 68705, 3171, 548995, 1265, 397505, 1145,
  268355, 16865, 790625, 1581187, 633, 397379, 266465, 4577,
  276545, 4337, 274529, 8673, 268481, 2289 ]

set_option maxHeartbeats 1500000 in
private lemma gen3 : generated 3 = col3 := by decide +kernel

private def col4 : List ℕ := [
  921665, 4217, 34091073, 8525889, 145473, 133233, 4211, 538689,
  12401, 137409, 3297, 134241, 2163, 536673, 137283, 1649,
  198753, 1139, 405569, 2169, 266339, 8433, 792641, 68705,
  3171, 1265, 397505, 1145, 268355, 790625, 633, 397379,
  266465, 276545, 4337, 274529, 268481, 2289 ]

set_option maxHeartbeats 1500000 in
private lemma gen4 : generated 4 = col4 := by decide +kernel

private def col5 : List ℕ := [
  4217, 8525889, 133233, 134241, 1649, 198753, 2169, 68705,
  1145, 633 ]

set_option maxHeartbeats 1500000 in
private lemma gen5 : generated 5 = col5 := by decide +kernel

def candidates : ℕ → List ℕ
  | 0 => col0
  | 1 => col1
  | 2 => col2
  | 3 => col3
  | 4 => col4
  | 5 => col5
  | _ => []

theorem candidates_eq (x : ℕ) (hx : x < 6) : generated x = candidates x := by
  have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gen0
  · exact gen1
  · exact gen2
  · exact gen3
  · exact gen4
  · exact gen5

theorem not_gap (x : ℕ) (hx : x < 6) : 1 ∉ candidates x := by
  have h : ∀ i : Fin 6, 1 ∉ candidates i.val := by decide +kernel
  exact h ⟨x,hx⟩

end Strip6
