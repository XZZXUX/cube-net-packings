import Strip6.Kernel
import Strip6.Plan
namespace Strip6

/-- The exact correspondence between a prefix of the scan and a real packing. -/
structure Snapshot {N : ℕ} (P : Plan N) (i f h : ℕ) : Prop where
  blank : f.testBit 0 = false
  flags : ∀ d, f.testBit d = true ↔ i+d < N ∧ P.root (i+d) < i
  paid : h = (P.free.filter (fun j => j < i)).card

variable {N : ℕ} {P : Plan N} {i f h : ℕ}

lemma start_snapshot (P : Plan N) : Snapshot P 0 0 0 := by
  constructor
  · exact Nat.zero_testBit _
  · intro d; simp
  · simp

lemma hole_allowed (p : Snapshot P i f h) (hi : i ∈ P.free)
    (hb : P.free.card ≤ 6) : h < 6 := by
  have hq : i ∉ P.free.filter (fun j => j < i) := by simp
  have hsub : insert i (P.free.filter (fun j => j < i)) ⊆ P.free :=
    Finset.insert_subset hi (Finset.filter_subset _ _)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hq] at hle
  rw [p.paid]
  omega

/-- Case of the next tile or gap. The mask accounts for precisely its class. -/
theorem piece_step (p : Snapshot P i f h) (hi : i < N) (hb : P.free.card ≤ 6) :
    ∃ m ∈ moves (i%6) f h, (inc m = 1 ↔ i ∈ P.free) ∧
      ∀ d, (f ||| m).testBit d = true ↔ i+d < N ∧ P.root (i+d) ≤ i := by
  have he : P.root i = i := by
    have hl := P.below i
    by_contra hn
    have ht := (p.flags 0).mpr ⟨hi,by simpa using lt_of_le_of_ne hl hn⟩
    rw [p.blank] at ht
    contradiction
  obtain ⟨m,ho,hm⟩ := P.move hi he
  have hd : f &&& m = 0 := by
    apply Nat.eq_of_testBit_eq
    intro d
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_contra hc
    rw [Bool.not_eq_false, Bool.and_eq_true, p.flags, hm] at hc
    omega
  refine ⟨m,?_,?_,?_⟩
  · rcases ho with ⟨hg,rfl⟩ | ⟨_,hmem⟩
    · simp [moves, hole_allowed p hg hb]
    · have hx : m ∈ (candidates (i%6)).filter (fun q => f &&& q == 0) :=
        List.mem_filter.mpr ⟨hmem,beq_iff_eq.mpr hd⟩
      unfold moves
      split <;> simp [hx]
  · rcases ho with ⟨hg,rfl⟩ | ⟨hg,hmem⟩
    · simp [inc,hg]
    · have hn : m ≠ 1 := by
        rintro rfl
        exact not_gap _ (Nat.mod_lt i (by decide)) hmem
      simp [inc,hg,hn]
  · intro d
    rw [Nat.testBit_or, Bool.or_eq_true, p.flags, hm]
    omega

lemma paid_update (p : Snapshot P i f h) {m l : ℕ} (hl : 0 < l)
    (hi : inc m = 1 ↔ i ∈ P.free)
    (hs : ∀ j, i < j → j < i+l → P.root j ≤ i) :
    h + inc m = (P.free.filter (fun j => j < i+l)).card := by
  by_cases he : i ∈ P.free
  · have eq : P.free.filter (fun j => j < i+l) =
        insert i (P.free.filter (fun j => j < i)) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨hj,hlt⟩
        have hq := (P.single j hj).2.1
        by_cases hji : i < j
        · have ha := hs j hji hlt
          omega
        · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt hji) with e|h
          · exact Or.inl e
          · exact Or.inr ⟨hj,h⟩
      · rintro (rfl|⟨hj,hlt⟩)
        · exact ⟨he,by omega⟩
        · exact ⟨hj,by omega⟩
    rw [hi.mpr he,eq,Finset.card_insert_of_notMem (by simp),p.paid]
  · have eq : P.free.filter (fun j => j < i+l) = P.free.filter (fun j => j < i) := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hj,hlt⟩
        have hq := (P.single j hj).2.1
        have hne : j ≠ i := by rintro rfl; contradiction
        by_cases hji : i < j
        · have ha := hs j hji hlt
          omega
        · exact ⟨hj,by omega⟩
      · exact fun hh => ⟨hh.1,by have := hh.2; omega⟩
    have hu : inc m ≠ 1 := mt hi.mp he
    have hz : inc m = 0 := by
      unfold inc at hu ⊢
      split at hu <;> simp_all
    rw [eq,hz,Nat.add_zero,p.paid]

theorem snapshot_step (p : Snapshot P i f h) {m l : ℕ} (hl : 0 < l)
    (hi : inc m = 1 ↔ i ∈ P.free)
    (hc : ∀ d, (f ||| m).testBit d = true ↔ i+d < N ∧ P.root (i+d) ≤ i)
    (hfill : ∀ d < l, (f ||| m).testBit d = true) (hend : (f ||| m).testBit l = false) :
    i+l ≤ N ∧ Snapshot P (i+l) ((f ||| m) >>> l) (h + inc m) := by
  have hlast := ((hc (l-1)).mp (hfill (l-1) (by omega))).1
  have hs (j : ℕ) (hj : i < j) (hj' : j < i+l) : P.root j ≤ i := by
    have ht := ((hc (j-i)).mp (hfill (j-i) (by omega))).2
    rwa [Nat.add_sub_of_le hj.le] at ht
  refine ⟨by omega,?_,?_,paid_update p hl hi hs⟩
  · rwa [Nat.testBit_shiftRight, Nat.add_zero]
  · intro d
    rw [Nat.testBit_shiftRight,hc,← Nat.add_assoc]
    constructor
    · exact fun hh => ⟨hh.1,by have := hh.2; omega⟩
    · rintro ⟨h1,h2⟩
      refine ⟨h1,?_⟩
      by_contra! he
      have hx := hs _ he h2
      rw [P.idem] at hx
      omega

end Strip6
