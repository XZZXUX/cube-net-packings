import Strip6.Nets

namespace Strip6

/-! Two strips, each with 3k-1 staircase nets. -/
def stair : Tile := [(0,0),(0,1),(1,1),(1,2),(2,2),(2,3)]

def copyAt (i : ℕ) : Tile :=
  stair.map (move (3 * ((i%2 : ℕ) : ℤ), 2 * ((i/2 : ℕ) : ℤ)))

def copies (k : ℕ) : List Tile := (List.range (6*k-2)).map copyAt

lemma stair_data : stair ∈ forms ∧ stair.Nodup ∧
    ∀ p ∈ stair, 0 ≤ p.1 ∧ p.1 < 3 ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1+1 := by decide +kernel

lemma copy_legal (i : ℕ) : Legal (copyAt i) := ⟨stair,stair_data.1,_,rfl⟩

lemma copy_nodup (i : ℕ) : (copyAt i).Nodup := by
  apply List.Nodup.map _ stair_data.2.1
  intro p q hp
  simp only [move, Prod.mk.injEq, add_right_inj] at hp
  exact Prod.ext hp.1 hp.2

lemma copy_unique {p : Cell} {i j : ℕ} (hi : p ∈ copyAt i) (hj : p ∈ copyAt j) : i = j := by
  obtain ⟨x,hx,he⟩ := List.mem_map.mp hi
  obtain ⟨y,hy,hf⟩ := List.mem_map.mp hj
  have h1 := stair_data.2.2 x hx
  have h2 := stair_data.2.2 y hy
  have h3 := he.trans hf.symm
  simp only [move, Prod.mk.injEq] at h3
  omega

theorem copies_pack (k : ℕ) : Packing (copies k) := by
  constructor
  · intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact copy_legal _
  · have aux (l : List ℕ) (h : l.Nodup) : (l.map copyAt).flatten.Nodup := by
      induction l with
      | nil => simp
      | cons i l ih =>
        obtain ⟨hn,hL⟩ := List.nodup_cons.mp h
        rw [List.map_cons, List.flatten_cons, List.nodup_append]
        refine ⟨copy_nodup _,ih hL,?_⟩
        rintro p hp _ hq rfl
        obtain ⟨t,ht,hq⟩ := List.mem_flatten.mp hq
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
        exact hn (copy_unique hp hq ▸ hj)
    exact aux _ List.nodup_range

theorem copies_inside (k : ℕ) : unionOf (copies k) ⊆ rectangle k := by
  intro p hp
  obtain ⟨t,ht,hp⟩ := mem_union.mp hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  have h := stair_data.2.2 x hx
  rw [List.mem_range] at hi
  rw [rect_mem]
  simp only [move]
  omega

theorem copies_holes {k : ℕ} (hk : 0 < k) :
    (rectangle k \ unionOf (copies k)).card = 12 := by
  have h := Finset.card_sdiff_add_card_eq_card (copies_inside k)
  rw [packing_size (copies_pack k), rect_size, copies, List.length_map, List.length_range] at h
  unfold copies
  omega

end Strip6
