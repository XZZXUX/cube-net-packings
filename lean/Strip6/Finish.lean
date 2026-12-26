import Strip6.Scan

namespace Strip6

/-! A closed finite table excluding a noninitial terminal state rules out all positive
heights divisible by six, with no upper bound on the length of the scan. -/

lemma nonterminal_next {N : ℕ} {P : Plan N} {tbl : ℕ → Row} {n i f h : ℕ}
    (ht : ValidFor tbl n 0 n) (hc : N%36 = 0) (hbudget : P.free.card ≤ 6)
    (hi : i < N) (state : ValidState tbl n (i%6) f h ((i/6)%6)) (p : Snapshot P i f h) :
    ∃ j g b, i < j ∧ j < N ∧ ValidState tbl n (j%6) g b ((j/6)%6) ∧ Snapshot P j g b := by
  obtain ⟨m,hm,he,hv⟩ := piece_step p hi hbudget
  obtain ⟨l,hl,ha,hb,ht',hn⟩ := step_sound ht state (Nat.mod_lt _ (by decide)) hm
  obtain ⟨hN,hp⟩ := snapshot_step p hl he hv ha hb
  have ec : (i%6+l)%6 = (i+l)%6 := by omega
  have er : (i/6%6+(i%6+l)/6)%6 = ((i+l)/6)%6 := by omega
  rw [ec, er] at ht' hn
  refine ⟨i+l, _, _, by omega, ?_,ht',hp⟩
  by_contra! hge
  have hg : (f ||| m) >>> l = 0 := by
    apply Nat.eq_of_testBit_eq
    intro d
    rw [Nat.zero_testBit]
    by_contra he'
    rw [Bool.not_eq_false,hp.flags] at he'
    omega
  exact hn ⟨by omega,hg,by omega⟩

theorem no_plan {N : ℕ} {tbl : ℕ → Row} {n : ℕ}
    (ht : ValidFor tbl n 0 n) (hfirst : ValidState tbl n 0 0 0 0)
    (hN : 0 < N) (hc : N%36 = 0) (P : Plan N) : 6 < P.free.card := by
  by_contra! hsmall
  have aux (q : ℕ) : ∀ i f h, N ≤ i+q → i < N →
      ValidState tbl n (i%6) f h ((i/6)%6) → Snapshot P i f h → False := by
    induction q with
    | zero => intro i f h h1 h2; omega
    | succ q ih =>
      intro i f h h1 hi hs hp
      obtain ⟨j,g,b,hij,hj,s,p⟩ := nonterminal_next ht hc hsmall hi hs hp
      exact ih j g b (by omega) hj s p
  exact aux N 0 0 0 (by omega) hN hfirst (start_snapshot P)

theorem lower_from_table {k : ℕ} (hk : 0 < k) {ts : List Tile}
    (hp : Packing ts) (hu : unionOf ts ⊆ rectangle k)
    {tbl : ℕ → Row} {n : ℕ} (ht : ValidFor tbl n 0 n) (hfirst : ValidState tbl n 0 0 0 0) :
    12 ≤ (rectangle k \ unionOf ts).card := by
  obtain ⟨p,hp'⟩ := make_plan hp hu
  have hh := no_plan ht hfirst (show 0 < 36*k by omega) (by omega) p
  rw [hp',gaps_size] at hh
  have htotal := Finset.card_sdiff_add_card_eq_card hu
  rw [packing_size hp, rect_size] at htotal
  omega

end Strip6
