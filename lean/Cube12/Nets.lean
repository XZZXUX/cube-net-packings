import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Flatten
import Mathlib.Data.Nat.Bitwise

/-!
All eleven free hexominoes that are cube nets. A placement consists of a translation of
one of their eight signed coordinate permutations. The translation is unrestricted.
-/
namespace Cube12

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

def Legal (t : Tile) : Prop := ∃ s ∈ standard, ∃ a b c : Bool, ∃ u : Cell,
  t = (s.map (orient a b c)).map (move u)

def Packing (ts : List Tile) : Prop := (∀ t ∈ ts, Legal t) ∧ ts.flatten.Nodup
def unionOf (ts : List Tile) : Finset Cell := ts.flatten.toFinset

def rect (w h : ℕ) : Finset Cell :=
  Finset.Icc (0 : ℤ) ((w : ℤ)-1) ×ˢ Finset.Icc (0 : ℤ) ((h : ℤ)-1)

def Fits (w h g : ℕ) : Prop :=
  ∃ ts : List Tile, Packing ts ∧ unionOf ts ⊆ rect w h ∧ (rect w h \ unionOf ts).card = g

def Covers (w h : ℕ) : Prop := ∃ g ≤ 12, Fits w h g

theorem shapes_size : ∀ t ∈ standard, t.length = 6 := by decide +kernel

lemma rect_mem {p : Cell} {w h : ℕ} :
    p ∈ rect w h ↔ 0 ≤ p.1 ∧ p.1 < w ∧ 0 ≤ p.2 ∧ p.2 < h := by
  rw [rect, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  omega

lemma rect_size (w h : ℕ) : (rect w h).card = w*h := by
  rw [rect, Finset.card_product, Int.card_Icc, Int.card_Icc]
  simp

lemma Legal.swap {t : Tile} (ht : Legal t) : Legal (t.map Prod.swap) := by
  obtain ⟨s,hs,a,b,c,u,rfl⟩ := ht
  refine ⟨s,hs,b,a,!c,u.swap,?_⟩
  rw [List.map_map, List.map_map, List.map_map]
  congr 1
  funext p
  cases c <;> rfl

lemma Fits.swap {w h g : ℕ} (hf : Fits w h g) : Fits h w g := by
  obtain ⟨ts,⟨hl,hd⟩,hin,hg⟩ := hf
  let us := ts.map (List.map Prod.swap)
  have he : us.flatten = ts.flatten.map Prod.swap := by
    rw [List.map_flatten]
  have hdu : us.flatten.Nodup := by
    rw [he]
    exact hd.map (fun p q h => by simpa using congrArg Prod.swap h)
  have hu : unionOf us ⊆ rect h w := by
    intro p hp
    rw [unionOf, he, List.mem_toFinset, List.mem_map] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    have heq := rect_mem.mp (hin (List.mem_toFinset.mpr hq))
    exact rect_mem.mpr ⟨heq.2.2.1, heq.2.2.2, heq.1, heq.2.1⟩
  refine ⟨us, ⟨?_,hdu⟩, hu, ?_⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact (hl s hs).swap
  · have ha := Finset.card_sdiff_add_card_eq_card hin
    have hb := Finset.card_sdiff_add_card_eq_card hu
    have hu' : (unionOf us).card = (unionOf ts).card := by
      rw [unionOf, unionOf, List.toFinset_card_of_nodup hdu,
        List.toFinset_card_of_nodup hd, he, List.length_map]
    rw [rect_size, hg] at ha
    rw [rect_size, Nat.mul_comm h w, hu'] at hb
    omega

lemma Covers.swap {w h : ℕ} (hw : Covers w h) : Covers h w := by
  obtain ⟨g,hg,hf⟩ := hw
  exact ⟨g,hg,hf.swap⟩

/-! We encode the 88 oriented choices by the net index and three low bits.
A singleton marks one hole. All nine parts below use this same encoding. -/

abbrev Piece := ℕ × Cell
abbrev Bag := List Piece

def raw (k : ℕ) : Tile :=
  standard[(k / 8) % 11]'(by
    have : standard.length = 11 := rfl
    rw [this]
    exact Nat.mod_lt _ (by decide))

def direction (k : ℕ) := orient (k/4%2 == 1) (k/2%2 == 1) (k%2 == 1)

def cells (t : Piece) : Tile :=
  if t.1 < 88 then ((raw t.1).map (direction t.1)).map (move t.2) else [t.2]

def places (s : Bag) := ((s.filter fun t => decide (t.1 < 88)).map cells)
def sites (s : Bag) : List Cell := (s.map cells).flatten
def gaps : Bag → ℕ
  | [] => 0
  | t :: ts => (if t.1 < 88 then 0 else 1) + gaps ts

theorem places_legal (s : Bag) : ∀ a ∈ places s, Legal a := by
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.mem_filter.mp ht).2
  rw [cells, if_pos h]
  exact ⟨raw t.1,List.getElem_mem _,_,_,_,_,rfl⟩

lemma sublist_places (s : Bag) : List.Sublist (places s).flatten (sites s) :=
  (List.filter_sublist.map cells).flatten

theorem sites_length (s : Bag) :
    (sites s).length = (places s).flatten.length + gaps s := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    by_cases h : t.1 < 88
    · simp only [sites, places, List.map_cons, List.filter_cons, h, decide_true,
        if_true, List.flatten_cons, List.length_append, gaps] at *
      omega
    · have h1 : cells t = [t.2] := by rw [cells, if_neg h]
      simp only [sites, places, List.map_cons, List.filter_cons, h, decide_false,
        Bool.false_eq_true, if_false, List.flatten_cons, List.length_append, gaps, h1,
        List.length_cons, List.length_nil] at *
      omega

def score (s : Bag) : Option Cell → ℕ
  | none => gaps s
  | some p => (sites s).count p

def goal (w h g : ℕ) : Option Cell → ℕ
  | none => g
  | some p => if 0 ≤ p.1 ∧ p.1 < w ∧ 0 ≤ p.2 ∧ p.2 < h then 1 else 0

def Exact (s : Bag) (w h g : ℕ) := ∀ z, score s z = goal w h g z

theorem exact_fits {s : Bag} {w h g : ℕ} (he : Exact s w h g) : Fits w h g := by
  have hc (p : Cell) : (sites s).count p = if p ∈ rect w h then 1 else 0 := by
    simpa only [score,goal,rect_mem] using he (some p)
  have hd : (sites s).Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro p
    rw [hc]
    split <;> decide
  have hr : (sites s).toFinset = rect w h := by
    ext p
    rw [List.mem_toFinset, ← List.count_pos_iff, hc]
    split <;> rename_i h <;> simp [h]
  have hsub : unionOf (places s) ⊆ rect w h := by
    rw [← hr]
    intro p hp
    exact List.mem_toFinset.mpr ((sublist_places s).subset (List.mem_toFinset.mp hp))
  have hnd := hd.sublist (sublist_places s)
  refine ⟨places s, ⟨places_legal s,hnd⟩,hsub,?_⟩
  have hn := Finset.card_sdiff_add_card_eq_card hsub
  have hl := congrArg Finset.card hr
  rw [List.toFinset_card_of_nodup hd,sites_length] at hl
  have hu : (unionOf (places s)).card = (places s).flatten.length :=
    List.toFinset_card_of_nodup hnd
  have hg : gaps s = g := he none
  omega

end Cube12
