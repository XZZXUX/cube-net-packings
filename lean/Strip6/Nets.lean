import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise

/-!
All eleven free hexominoes that are cube nets. A placement consists of a translation of
one of their eight signed coordinate permutations. The translation is unrestricted.
-/
namespace Strip6

abbrev Cell := ℤ × ℤ
abbrev Tile := List Cell

def standard : List Tile :=
  [
    [(0,0),(0,1),(0,2),(1,1),(2,1),(3,1) ],
    [(0,0),(0,1),(0,2),(1,2),(1,3),(1,4) ],
    [(0,0),(0,1),(1,1),(1,2),(1,3),(2,1) ],
    [(0,0),(0,1),(1,1),(1,2),(1,3),(2,2) ],
    [(0,0),(0,1),(1,1),(1,2),(1,3),(2,3) ],
    [(0,0),(0,1),(1,1),(1,2),(2,1),(3,1) ],
    [(0,0),(0,1),(1,1),(1,2),(2,2),(2,3) ],
    [(0,0),(0,1),(1,1),(2,1),(2,2),(3,1) ],
    [(0,0),(0,1),(1,1),(2,1),(3,1),(3,2) ],
    [(0,1),(1,0),(1,1),(1,2),(1,3),(2,1) ],
    [(0,1),(1,0),(1,1),(1,2),(1,3),(2,2) ] ]

def signed (b : Bool) (v : ℤ) := if b then -v else v

def orient (a b c : Bool) (p : Cell) : Cell :=
  let q := if c then p.swap else p
  (signed a q.1, signed b q.2)

def move (u p : Cell) : Cell := (u.1+p.1, u.2+p.2)

def bits : List Bool := [false,true]

def forms : List Tile :=
  standard.flatMap fun t => bits.flatMap fun a => bits.flatMap fun b =>
    bits.map fun c => t.map (orient a b c)

def Legal (t : Tile) : Prop := ∃ f ∈ forms, ∃ u : Cell, t = f.map (move u)

def Packing (ts : List Tile) : Prop := (∀ t ∈ ts, Legal t) ∧ ts.flatten.Nodup

def unionOf (ts : List Tile) : Finset Cell := ts.flatten.toFinset

lemma mem_union {p : Cell} {ts : List Tile} :
    p ∈ unionOf ts ↔ ∃ t ∈ ts, p ∈ t := by
  rw [unionOf, List.mem_toFinset, List.mem_flatten]

set_option maxHeartbeats 2000000 in
lemma data_checked : ∀ s ∈ forms, s.length = 6 ∧
    ∀ x ∈ s, ∀ y ∈ s, x.1 ≤ y.1 + 4 ∧ x.2 ≤ y.2 + 4 := by decide +kernel

lemma tile_size {t : Tile} (h : Legal t) : t.length = 6 := by
  obtain ⟨s,hs,u,rfl⟩ := h
  rw [List.length_map]
  exact (data_checked s hs).1

theorem packing_size {ts : List Tile} (h : Packing ts) :
    (unionOf ts).card = 6 * ts.length := by
  have aux (ss : List Tile) (hL : ∀ t ∈ ss, Legal t) : ss.flatten.length = 6 * ss.length := by
    induction ss with
    | nil => rfl
    | cons t ss ih =>
      rw [List.flatten_cons, List.length_append, tile_size (hL t (by simp)), ih
        (fun u hu => hL u (List.mem_cons_of_mem t hu)), List.length_cons, Nat.mul_succ]
      omega
  rw [unionOf, List.toFinset_card_of_nodup h.2]
  exact aux ts h.1

theorem packing_unique {ts : List Tile} (hd : ts.flatten.Nodup) {t u : Tile}
    (ht : t ∈ ts) (hu : u ∈ ts) {p : Cell} (hp : p ∈ t) (hq : p ∈ u) : t = u := by
  induction ts with
  | nil => simp at ht
  | cons v ss ih =>
    rw [List.flatten_cons, List.nodup_append] at hd
    rcases List.mem_cons.mp ht with rfl | ht' <;> rcases List.mem_cons.mp hu with rfl | hu'
    · rfl
    · exact (hd.2.2 p hp p (List.mem_flatten.mpr ⟨_,hu',hq⟩) rfl).elim
    · exact (hd.2.2 p hq p (List.mem_flatten.mpr ⟨_,ht',hp⟩) rfl).elim
    · exact ih hd.2.1 ht' hu'

def rectangle (k : ℕ) : Finset Cell :=
  Finset.Icc (0 : ℤ) 5 ×ˢ Finset.Icc (0 : ℤ) (6 * (k : ℤ) - 1)

lemma rect_mem {p : Cell} {k : ℕ} :
    p ∈ rectangle k ↔ 0 ≤ p.1 ∧ p.1 < 6 ∧ 0 ≤ p.2 ∧ p.2 < 6 * (k : ℤ) := by
  rw [rectangle, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  omega

lemma rect_size (k : ℕ) : (rectangle k).card = 36 * k := by
  rw [rectangle, Finset.card_product, Int.card_Icc, Int.card_Icc]
  change 6 * (6 * (k : ℤ) - 1 + 1 - 0).toNat = 36 * k
  omega

def pos (p : Cell) : ℕ := p.1.toNat + 6 * p.2.toNat
def site (i : ℕ) : Cell := ((i % 6 : ℕ), (i / 6 : ℕ))

lemma site_pos {p : Cell} {k : ℕ} (h : p ∈ rectangle k) : site (pos p) = p := by
  rw [rect_mem] at h
  apply Prod.ext <;> simp only [site, pos] <;> omega

lemma pos_site (i : ℕ) : pos (site i) = i := by
  simp only [pos, site, Int.toNat_natCast]
  omega

lemma pos_mem {p : Cell} {k : ℕ} (h : p ∈ rectangle k) : pos p < 36 * k := by
  rw [rect_mem] at h
  unfold pos
  omega

lemma site_mem {i k : ℕ} : site i ∈ rectangle k ↔ i < 36 * k := by
  rw [rect_mem]
  simp only [site]
  omega

def gaps (ts : List Tile) (k : ℕ) := (rectangle k \ unionOf ts).image pos

lemma gaps_size (ts : List Tile) (k : ℕ) :
    (gaps ts k).card = (rectangle k \ unionOf ts).card := by
  apply Finset.card_image_of_injOn
  intro p hp q hq e
  rw [← site_pos (Finset.mem_sdiff.mp hp).1, e, site_pos (Finset.mem_sdiff.mp hq).1]

lemma gap_iff {i k : ℕ} {ts : List Tile} :
    i ∈ gaps ts k ↔ i < 36 * k ∧ site i ∉ unionOf ts := by
  rw [gaps, Finset.mem_image]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hp
    exact ⟨pos_mem h1,by rwa [site_pos h1]⟩
  · rintro ⟨hi,h⟩
    exact ⟨site i,Finset.mem_sdiff.mpr ⟨site_mem.mpr hi,h⟩,pos_site i⟩

end Strip6
