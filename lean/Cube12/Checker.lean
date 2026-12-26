import Cube12.Stable

namespace Cube12

/-! Finite verification. As each cell is read, test its two coordinates and mark
its row-major index. A repeated cell would have its flag set already. -/

def addr (w : ℕ) (p : Cell) := p.1.toNat + w*p.2.toNat

def visit (w h : ℕ) : List Cell → ℕ → Bool
  | [], _ => true
  | p :: ps, f =>
    let i := addr w p
    decide (0 ≤ p.1 ∧ p.1 < w ∧ 0 ≤ p.2 ∧ p.2 < h) &&
      !f.testBit i && visit w h ps (f ||| 2^i)

lemma visit_ok {w h : ℕ} {ps : List Cell} {f : ℕ} (hv : visit w h ps f = true) :
    ps.Nodup ∧ ∀ p ∈ ps, p ∈ rect w h ∧ f.testBit (addr w p) = false := by
  induction ps generalizing f with
  | nil => simp
  | cons p ps ih =>
    simp only [visit,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hv
    obtain ⟨hd,hs⟩ := ih hv.2
    have aux (x : Cell) (hx : x ∈ ps) :
        x ∈ rect w h ∧ f.testBit (addr w x) = false ∧ addr w p ≠ addr w x := by
      obtain ⟨hh,hb⟩ := hs x hx
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at hb
      exact ⟨hh,hb.1,by omega⟩
    refine ⟨List.nodup_cons.mpr ⟨fun h => (aux p h).2.2 rfl,hd⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h'
    · exact ⟨rect_mem.mpr hv.1.1,hv.1.2⟩
    · exact ⟨(aux x h').1,(aux x h').2.1⟩

def check (s : Bag) (w h g : ℕ) : Bool :=
  let pts := sites s
  (gaps s == g) && (pts.length == w*h) && visit w h pts 0

theorem check_sound {s : Bag} {w h g : ℕ} (hv : check s w h g = true) :
    Exact s w h g := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at hv
  obtain ⟨hd,hs⟩ := visit_ok hv.2
  have he : (sites s).toFinset = rect w h := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun p hp => (hs p (List.mem_toFinset.mp hp)).1
    · rw [List.toFinset_card_of_nodup hd,rect_size,hv.1.2]
  intro z
  cases z with
  | none => exact hv.1.1
  | some p =>
    have hmem : p ∈ sites s ↔ 0 ≤ p.1 ∧ p.1 < w ∧ 0 ≤ p.2 ∧ p.2 < h := by
      rw [← List.mem_toFinset, he, rect_mem]
    simp only [score,goal,← hmem]
    split
    · exact List.count_eq_one_of_mem hd (by assumption)
    · exact List.count_eq_zero_of_not_mem (by assumption)

structure Row where
  nw : Bag
  ne : Bag
  n : Bag

structure Grid where
  north : Row
  south : Row
  mid : Row

def row (r : Row) (i : ℕ) : Bag := extend (6,0) r.nw r.ne r.n i

def grid (t : Grid) (i j : ℕ) : Bag :=
  extend (0,6) (row t.north i) (row t.south i) (row t.mid i) j

def Line (w h g : ℕ) : Prop := ∀ i : ℕ, Fits (w+6*i) h g
def Plane (w h g : ℕ) : Prop := ∀ i j : ℕ, Fits (w+6*i) (h+6*j) g

def oneOK (t : Row) (w h g : ℕ) :=
  check (row t 0) w h g && check (row t 1) (w+6) h g

def fourOK (t : Grid) (w h g : ℕ) :=
  check (grid t 0 0) w h g && check (grid t 1 0) (w+6) h g &&
  check (grid t 0 1) w (h+6) g && check (grid t 1 1) (w+6) (h+6) g

theorem one_direction (t : Row) {w h g : ℕ} (ht : oneOK t w h g = true) :
    Line w h g := by
  simp only [oneOK,Bool.and_eq_true] at ht
  have hs : Stable (6,0) (fun i => score (row t i)) :=
    extend_stable _ _ _ _
  intro i
  apply exact_fits (s := row t i)
  exact hs.agree (goal_x w h g 6) (check_sound ht.1) (check_sound ht.2) i

theorem four_checks (t : Grid) {w h g : ℕ} (ht : fourOK t w h g = true) :
    Plane w h g := by
  simp only [fourOK,Bool.and_eq_true] at ht
  have s (a : Row) : Stable (6,0) (fun i => score (row a i)) := extend_stable _ _ _ _
  have hx (j : ℕ) : Stable (6,0) (fun i => score (grid t i j)) :=
    stable_extend (s t.north) (s t.south) (s t.mid) _ j
  intro i j
  have h0 := (hx 0).agree (goal_x w h g 6)
    (check_sound ht.1.1.1) (check_sound ht.1.1.2) i
  have h1 := (hx 1).agree (goal_x w (h+6) g 6)
    (check_sound ht.1.2) (check_sound ht.2) i
  have hy : Stable (0,6) (fun b => score (grid t i b)) :=
    extend_stable _ _ _ _
  exact exact_fits (s := grid t i j) (hy.agree (goal_y (w+6*i) h g 6) h0 h1 j)

end Cube12
