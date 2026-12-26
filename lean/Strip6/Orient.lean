import Strip6.Nets

namespace Strip6

/-! Orient the least row-major cell of a net at the pivot and list its possible masks. -/

def accept (x : ℕ) (z : Cell) : Bool :=
  decide (0 ≤ z.1 ∧ z.1 < 6 ∧ (x : ℤ) ≤ z.1 + 6 * z.2)

def offsets (x : ℕ) (v : Cell) : ℕ := (v.1 + 6 * v.2 - (x : ℤ)).toNat

def code (x : ℕ) : Tile → ℕ
  | [] => 0
  | v :: t => 2 ^ offsets x v ||| code x t

lemma code_bit (x i : ℕ) (t : Tile) :
    (code x t).testBit i = true ↔ ∃ p ∈ t, offsets x p = i := by
  induction t with
  | nil => simp [code]
  | cons v t ih =>
    simp only [code, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (hp | ⟨q,hq,he⟩)
      · exact ⟨v,Or.inl rfl,by omega⟩
      · exact ⟨q,Or.inr hq,he⟩
    · rintro ⟨q,rfl|hq,he⟩
      · left; omega
      · exact Or.inr ⟨q,hq,he⟩

def anchored (x : ℕ) (s : Tile) (p : Cell) : Tile :=
  s.map (move ((x : ℤ)-p.1,-p.2))

def generated (x : ℕ) : List ℕ :=
  (forms.flatMap fun s => s.filterMap fun p =>
    let t := anchored x s p
    if t.all (accept x) then some (code x t) else none).eraseDups

def shiftRow (i : ℕ) (q : Cell) : Cell := (q.1,q.2 - ((i/6 : ℕ) : ℤ))

lemma anchor_eq {i : ℕ} {a p : Cell} (s : Tile) (hp : move a p = site i) :
    anchored (i%6) s p = (s.map (move a)).map (shiftRow i) := by
  simp only [move, site, Prod.mk.injEq] at hp
  rw [anchored, List.map_map]
  congr 1
  funext q
  apply Prod.ext <;> simp only [Function.comp_apply, shiftRow, move] <;> omega

lemma offset_eq {k i : ℕ} {p : Cell} (h : p ∈ rectangle k) (hl : i ≤ pos p) :
    accept (i%6) (shiftRow i p) = true ∧ offsets (i%6) (shiftRow i p) + i = pos p := by
  rw [rect_mem] at h
  unfold pos at *
  constructor
  · unfold accept
    apply decide_eq_true
    simp only [shiftRow]
    omega
  · simp only [offsets, shiftRow]
    omega

theorem generated_complete {i k : ℕ} {t : Tile} (ht : Legal t) (hp : site i ∈ t)
    (hin : ∀ q ∈ t, q ∈ rectangle k) (hmin : ∀ q ∈ t, i ≤ pos q) :
    ∃ m ∈ generated (i%6), ∀ d, m.testBit d = true ↔ site (i+d) ∈ t := by
  have hfit : (t.map (shiftRow i)).all (accept (i%6)) = true := by
    apply List.all_eq_true.mpr
    intro p h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact (offset_eq (hin q hq) (hmin q hq)).1
  refine ⟨code (i%6) (t.map (shiftRow i)),?_,?_⟩
  · obtain ⟨s,hs,a,rfl⟩ := ht
    obtain ⟨p,hp,he⟩ := List.mem_map.mp hp
    rw [generated, List.mem_eraseDups]
    refine List.mem_flatMap.mpr ⟨s,hs,List.mem_filterMap.mpr ⟨p,hp,?_⟩⟩
    simp only [anchor_eq s he, hfit, if_true]
  · intro d
    rw [code_bit]
    constructor
    · rintro ⟨_,hz,he⟩
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
      have h := (offset_eq (hin q hq) (hmin q hq)).2
      rw [show i+d = pos q by omega, site_pos (hin q hq)]
      exact hq
    · intro hq
      have h := (offset_eq (hin _ hq) (hmin _ hq)).2
      rw [pos_site] at h
      exact ⟨_,List.mem_map.mpr ⟨_,hq,rfl⟩,by omega⟩

end Strip6
