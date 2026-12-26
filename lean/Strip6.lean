import Strip6.Stair
import Strip6.Finish
import Strip6.AllRows
namespace Strip6

theorem lower {k : ℕ} (hk : 0 < k) {ts : List Tile}
    (hp : Packing ts) (hin : unionOf ts ⊆ rectangle k) :
    12 ≤ (rectangle k \ unionOf ts).card := by
  apply lower_from_table hk hp hin all_rows
  refine ⟨0,by decide,?_⟩
  rw [first_row]
  decide

/-- Optimal hole count for the whole infinite family of boards. -/
theorem minimum (k : ℕ) (hk : 0 < k) :
    IsLeast {d : ℕ | ∃ ts : List Tile, Packing ts ∧ unionOf ts ⊆ rectangle k ∧
      (rectangle k \ unionOf ts).card = d} 12 := by
  refine ⟨⟨copies k,copies_pack k,copies_inside k,copies_holes hk⟩,?_⟩
  rintro d ⟨ts,hp,hin,rfl⟩
  exact lower hk hp hin

/-- Equivalently, at most 6k-2 nets fit, and this many fit. -/
theorem max_nets (k : ℕ) (hk : 0 < k) :
    IsGreatest {m : ℕ | ∃ ts : List Tile, Packing ts ∧ unionOf ts ⊆ rectangle k ∧
      ts.length = m} (6*k-2) := by
  refine ⟨⟨copies k,copies_pack k,copies_inside k,by simp [copies]⟩,?_⟩
  rintro m ⟨ts,hp,hin,rfl⟩
  have hh := lower hk hp hin
  have ht := Finset.card_sdiff_add_card_eq_card hin
  rw [packing_size hp,rect_size] at ht
  omega

end Strip6

#print axioms Strip6.data_checked
#print axioms Strip6.packing_size
#print axioms Strip6.rect_size
#print axioms Strip6.gaps_size
#print axioms Strip6.copies_pack
#print axioms Strip6.copies_inside
#print axioms Strip6.copies_holes
#print axioms Strip6.generated_complete
#print axioms Strip6.candidates_eq
#print axioms Strip6.not_gap
#print axioms Strip6.make_plan
#print axioms Strip6.Plan.move
#print axioms Strip6.chunk_sound
#print axioms Strip6.ValidFor.combine
#print axioms Strip6.shift_valid
#print axioms Strip6.step_sound
#print axioms Strip6.start_snapshot
#print axioms Strip6.piece_step
#print axioms Strip6.snapshot_step
#print axioms Strip6.nonterminal_next
#print axioms Strip6.no_plan
#print axioms Strip6.lower_from_table
#print axioms Strip6.first_row
#print axioms Strip6.all_rows
#print axioms Strip6.lower
#print axioms Strip6.minimum
#print axioms Strip6.max_nets
