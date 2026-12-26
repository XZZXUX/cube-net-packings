import Strip6.Candidates

namespace Strip6

/-!
Finite certificate checker. The storage layout and the witnesses are untrusted data.
Every legal move is checked, including the extra unit square when the budget permits.
The code never uses external evaluation.
-/

structure Row where
  col : ℕ
  field : ℕ
  holes : ℕ
  phases : ℕ
deriving DecidableEq

inductive Storage where
  | leaf (w : ℕ)
  | node (l r : Storage)

def fetch : Storage → ℕ → ℕ
  | .leaf w, i => (w >>> (37*i)) &&& 137438953471
  | .node l r, i =>
    if i % 2 == 0 then fetch l (i >>> 1) else fetch r (i >>> 1)

def decode (v : ℕ) : Row :=
  ⟨(v >>> 6) &&& 7, v >>> 12, (v >>> 9) &&& 7, v &&& 63⟩

def inc (m : ℕ) : ℕ := if m == 1 then 1 else 0

def moves (x f h : ℕ) : List ℕ :=
  let ns := (candidates x).filter (fun m => f &&& m == 0)
  if h < 6 then 1 :: ns else ns

def nextID (w : ℕ) : ℕ := (w >>> 5) &&& 65535
def runLength (w : ℕ) : ℕ := w &&& 31

def shiftOK (a b d : ℕ) : Bool :=
  a &&& (((b &&& 63) ||| (b <<< 6)) >>> (d%6)) == a

def stepOK (table : ℕ → Row) (n : ℕ) (s : Row) (m w : ℕ) : Bool :=
  let i := nextID w
  let l := runLength w
  let t := table i
  let g := s.field ||| m
  let low := 2^l - 1
  decide (i < n) && decide (0 < l) && (g &&& low == low) && !g.testBit l &&
    (t.col == (s.col+l)%6) && (t.field == g >>> l) && (t.holes == s.holes + inc m) &&
    shiftOK s.phases t.phases ((s.col+l)/6) &&
    !(t.col == 0 && t.field == 0 && t.phases.testBit 0)

def stepsOK (table : ℕ → Row) (n : ℕ) (s : Row) : List ℕ → ℕ → Bool
  | [], _ => true
  | m :: ms, w => stepOK table n s m w && stepsOK table n s ms (w >>> 21)

def rowOK (table : ℕ → Row) (n i w : ℕ) : Bool :=
  let s := table i
  stepsOK table n s (moves s.col s.field s.holes) w

/-- Six bits specify how many 21-bit witnesses to skip in this data stream.
The checker inspects all moves independently of the stated length. -/
def chunk (table : ℕ → Row) (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | i, cnt+1, data =>
    let s := (data &&& 63) * 21
    let w := data >>> 6
    rowOK table n i (w &&& (2^s-1)) && chunk table n (i+1) cnt (w >>> s)

def ValidFor (table : ℕ → Row) (n start len : ℕ) : Prop :=
  ∀ i, start ≤ i → i < start + len → ∃ w, rowOK table n i w = true

theorem chunk_sound {table : ℕ → Row} {n start len : ℕ} (data : ℕ)
    (ok : chunk table n start len data = true) : ValidFor table n start len := by
  induction len generalizing start data with
  | zero => intro i hi hi'; omega
  | succ l ih =>
    rw [chunk, Bool.and_eq_true] at ok
    intro i hlo hhi
    by_cases he : i = start
    · subst i; exact ⟨_,ok.1⟩
    · exact ih _ ok.2 i (by omega) (by omega)

theorem ValidFor.combine {table : ℕ → Row} {n k x y : ℕ}
    (ha : ValidFor table n k x) (hb : ValidFor table n (k+x) y) :
    ValidFor table n k (x+y) := by
  intro i hlo hhi
  by_cases hi : i < k+x
  · exact ha i hlo hi
  · exact hb i (by omega) (by omega)

lemma step_witness {table : ℕ → Row} {n w : ℕ} {s : Row} {ms : List ℕ}
    (ok : stepsOK table n s ms w = true) {m : ℕ} (hm : m ∈ ms) :
    ∃ v, stepOK table n s m v = true := by
  induction ms generalizing w with
  | nil => simp at hm
  | cons h ms ih =>
    rw [stepsOK, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp hm with rfl | hmt
    · exact ⟨_,ok.1⟩
    · exact ih ok.2 hmt

lemma shift_valid {a b d r : ℕ} (ok : shiftOK a b d = true)
    (hr : r < 6) (h : a.testBit r = true) : b.testBit ((r+d)%6) = true := by
  have he : a &&& (((b &&& 63) ||| (b <<< 6)) >>> (d%6)) = a := beq_iff_eq.mp ok
  have hh := congrArg (fun k : ℕ => k.testBit r) he
  simp only [Nat.testBit_and, h, Bool.true_and, Nat.testBit_shiftRight,
    Nat.testBit_or, Nat.testBit_shiftLeft] at hh
  have hb (i : ℕ) : (63 : ℕ).testBit i = decide (i < 6) := Nat.testBit_two_pow_sub_one 6 i
  rw [hb] at hh
  have ht : (b.testBit (d%6+r) = true ∧ d%6+r < 6) ∨ 6 ≤ d%6+r ∧ b.testBit (d%6+r-6) = true := by
    simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hh
  by_cases hd : d%6+r < 6
  · rw [show (r+d)%6=d%6+r by omega]
    exact (ht.resolve_right (fun ht => (Nat.not_le.mpr hd) ht.1)).1
  · rw [show (r+d)%6=d%6+r-6 by omega]
    exact (ht.resolve_left (fun x => hd x.2)).2

lemma full_prefix {g l : ℕ} (h : g &&& (2^l-1) = 2^l-1) :
    ∀ i < l, g.testBit i = true := by
  intro i hi
  have he := congrArg (fun k : ℕ => k.testBit i) h
  simpa only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi,
    Bool.and_true] using he

def ValidState (table : ℕ → Row) (n x f h r : ℕ) : Prop :=
  ∃ i < n, (table i).col = x ∧ (table i).field = f ∧ (table i).holes = h ∧
    (table i).phases.testBit r = true

theorem step_sound {table : ℕ → Row} {n x f h r m : ℕ}
    (cert : ValidFor table n 0 n) (hv : ValidState table n x f h r) (hr : r < 6)
    (hm : m ∈ moves x f h) :
    ∃ l : ℕ, 0 < l ∧ (∀ i < l, (f ||| m).testBit i = true) ∧
      (f ||| m).testBit l = false ∧
      ValidState table n ((x+l)%6) ((f ||| m) >>> l) (h + inc m) ((r+(x+l)/6)%6) ∧
      ¬((x+l)%6 = 0 ∧ (f ||| m) >>> l = 0 ∧ (r+(x+l)/6)%6 = 0) := by
  obtain ⟨i,hi,rfl,rfl,rfl,hp⟩ := hv
  obtain ⟨w,hw⟩ := cert i (Nat.zero_le i) (by omega)
  unfold rowOK at hw
  obtain ⟨z,hz⟩ := step_witness hw hm
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true'] at hz
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn,hl⟩,hu⟩,ht⟩,hx⟩,hf⟩,hh⟩,hs⟩,he⟩ := hz
  have hq := shift_valid hs hr hp
  refine ⟨runLength z, hl, full_prefix hu, ht, ⟨nextID z,hn,hx,hf,hh,hq⟩, ?_⟩
  rintro ⟨h1,h2,h3⟩
  rw [h3] at hq
  simp [hx.trans h1, hf.trans h2, hq] at he

end Strip6
