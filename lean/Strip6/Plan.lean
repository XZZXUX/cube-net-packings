import Strip6.Candidates

namespace Strip6

/-! A geometric packing gives a partition into net placements and isolated gaps.
Each class is labelled by its least row-major index. -/

structure Plan (N : ℕ) where
  root : ℕ → ℕ
  free : Finset ℕ
  below : ∀ i, root i ≤ i
  idem : ∀ i, root (root i) = root i
  single : ∀ i ∈ free, i < N ∧ root i = i ∧ ∀ j, root j = i → j = i
  shape : ∀ i < N, root i = i → i ∉ free →
    ∃ m ∈ candidates (i%6), ∀ d, m.testBit d = true ↔ i+d < N ∧ root (i+d) = i

def Same (ts : List Tile) (i j : ℕ) : Prop :=
  i = j ∨ ∃ t ∈ ts, site i ∈ t ∧ site j ∈ t

variable {ts : List Tile}

lemma reverse_same {i j : ℕ} (h : Same ts i j) : Same ts j i := by
  rcases h with rfl | ⟨t,ht,hi,hj⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨t,ht,hj,hi⟩

lemma join_same (h : Packing ts) {i j l : ℕ} (ha : Same ts i j) (hb : Same ts j l) :
    Same ts i l := by
  rcases ha with rfl | ⟨t,ht,hi,hj⟩
  · exact hb
  rcases hb with rfl | ⟨u,hu,hj',hl⟩
  · exact Or.inr ⟨t,ht,hi,hj⟩
  have he := packing_unique h.2 ht hu hj hj'
  subst u
  exact Or.inr ⟨t,ht,hi,hl⟩

lemma class_nonempty (ts : List Tile) (i : ℕ) : ∃ j, Same ts i j := ⟨i,Or.inl rfl⟩

open scoped Classical

noncomputable def leader (ts : List Tile) (i : ℕ) := Nat.find (class_nonempty ts i)

lemma leader_same (ts : List Tile) (i : ℕ) : Same ts i (leader ts i) :=
  Nat.find_spec (class_nonempty ts i)

lemma leader_le {i j : ℕ} (h : Same ts i j) : leader ts i ≤ j :=
  Nat.find_min' (class_nonempty ts i) h

lemma leader_iff (h : Packing ts) {i j : ℕ} :
    leader ts i = leader ts j ↔ Same ts i j := by
  constructor
  · intro he
    have ht := leader_same ts i
    rw [he] at ht
    exact join_same h ht (reverse_same (leader_same ts j))
  · intro he
    exact Nat.le_antisymm (leader_le (join_same h he (leader_same ts j)))
      (leader_le (join_same h (reverse_same he) (leader_same ts i)))

lemma singleton_same {i j : ℕ} (hg : site i ∉ unionOf ts) (h : Same ts i j) : i = j := by
  rcases h with he | ⟨t,ht,hi,_⟩
  · exact he
  · exact (hg (mem_union.mpr ⟨t,ht,hi⟩)).elim

lemma class_member (h : Packing ts) {i j : ℕ} {t : Tile} (ht : t ∈ ts)
    (hi : site i ∈ t) (hh : leader ts i = i) :
    site j ∈ t ↔ leader ts j = i := by
  constructor
  · intro hj
    exact ((leader_iff h).mpr (Or.inr ⟨t,ht,hj,hi⟩)).trans hh
  · intro he
    have hs : Same ts i j := (leader_iff h).mp (hh.trans he.symm)
    rcases hs with rfl | ⟨u,hu,hp,hq⟩
    · exact hi
    · have heq := packing_unique h.2 ht hu hi hp
      subst u
      exact hq

theorem make_plan {k : ℕ} (h : Packing ts) (hin : unionOf ts ⊆ rectangle k) :
    ∃ p : Plan (36*k), p.free = gaps ts k := by
  refine ⟨⟨leader ts,gaps ts k,?_,?_,?_,?_⟩,rfl⟩
  · intro i
    exact leader_le (Or.inl rfl)
  · intro i
    exact (leader_iff h).mpr (reverse_same (leader_same ts i))
  · intro i hi
    obtain ⟨hlt,hg⟩ := gap_iff.mp hi
    have hl := (singleton_same hg (leader_same ts i)).symm
    refine ⟨hlt,hl,?_⟩
    intro j he
    exact (singleton_same hg ((leader_iff h).mp (hl.trans he.symm))).symm
  · intro i hlt hl hn
    have hu : site i ∈ unionOf ts := by
      by_contra he
      exact hn (gap_iff.mpr ⟨hlt,he⟩)
    obtain ⟨t,ht,hi⟩ := mem_union.mp hu
    have hb (q) (hq : q ∈ t) := hin (mem_union.mpr ⟨t,ht,hq⟩)
    have hmin (q) (hq : q ∈ t) : i ≤ pos q := by
      have e : Same ts i (pos q) := Or.inr ⟨t,ht,hi,by rwa [site_pos (hb q hq)]⟩
      exact hl ▸ leader_le e
    obtain ⟨m,hm,hm'⟩ := generated_complete (h.1 t ht) hi hb hmin
    rw [candidates_eq _ (Nat.mod_lt i (by decide))] at hm
    refine ⟨m,hm,?_⟩
    intro d
    rw [hm' d]
    constructor
    · intro he
      exact ⟨site_mem.mp (hb _ he),(class_member h ht hi hl).mp he⟩
    · exact fun he => (class_member h ht hi hl).mpr he.2

lemma Plan.move {N : ℕ} (P : Plan N) {i : ℕ} (hi : i < N) (he : P.root i = i) :
    ∃ m, ((i ∈ P.free ∧ m = 1) ∨ (i ∉ P.free ∧ m ∈ candidates (i%6))) ∧
      ∀ d, m.testBit d = true ↔ i+d < N ∧ P.root (i+d) = i := by
  by_cases hh : i ∈ P.free
  · refine ⟨1,Or.inl ⟨hh,rfl⟩,?_⟩
    intro d
    have hbit : (1 : ℕ).testBit d = true ↔ d = 0 := by
      rw [show (1 : ℕ) = 2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq]; omega
    rw [hbit]
    constructor
    · rintro rfl; exact ⟨hi,he⟩
    · intro hr
      have he' := (P.single i hh).2.2 _ hr.2
      omega
  · obtain ⟨m,hm,he'⟩ := P.shape i hi he hh
    exact ⟨m,Or.inr ⟨hh,hm⟩,he'⟩

end Strip6
