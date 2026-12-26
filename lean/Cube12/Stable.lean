import Cube12.Nets

namespace Cube12

/-! Equality of the two initial profiles determines every later one.
None records the number of singleton holes and some p the coverage at p. -/

abbrev Test := Option Cell
def back (d : Cell) : Test → Test
  | none => none
  | some p => some (p.1 - d.1, p.2 - d.2)

def slide (d : Cell) (s : Bag) : Bag :=
  s.map (fun t => (t.1,move d t.2))

lemma score_append (s t : Bag) (z : Test) :
    score (s ++ t) z = score s z + score t z := by
  cases z with
  | none =>
    simp only [score]
    induction s with
    | nil => simp [gaps]
    | cons p s ih => simp only [List.cons_append,gaps,ih,Nat.add_assoc]
  | some p => simp [score,sites]

lemma sites_slide (d : Cell) (s : Bag) :
    sites (slide d s) = (sites s).map (move d) := by
  have hc (t : Piece) : cells (t.1,move d t.2) = (cells t).map (move d) := by
    simp only [cells]
    split
    · rw [List.map_map (f := move t.2)]
      have eq : move (move d t.2) = move d ∘ move t.2 := by
        funext p
        apply Prod.ext <;> simp [move,Int.add_assoc]
      rw [eq]
    · rfl
  induction s with
  | nil => rfl
  | cons t s ih =>
    change cells (t.1,move d t.2) ++ sites (slide d s) =
      (cells t ++ sites s).map (move d)
    rw [List.map_append, hc, ih]

lemma count_slide (d p : Cell) (L : List Cell) :
    (L.map (move d)).count p = L.count (p.1-d.1,p.2-d.2) := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    rw [List.map_cons,List.count_cons, List.count_cons, ih]
    have hm : move d q = p ↔ q = (p.1-d.1,p.2-d.2) := by
      simp only [Prod.ext_iff,move]
      omega
    simp only [beq_iff_eq,hm]

lemma score_slide (d : Cell) (s : Bag) (z : Test) :
    score (slide d s) z = score s (back d z) := by
  cases z with
  | none =>
    simp only [back,score]
    induction s with
    | nil => rfl
    | cons t s ih =>
      change (if t.1 < 88 then 0 else 1) + gaps (slide d s) = _
      rw [gaps,ih]
  | some p =>
    simp only [score,back,sites_slide,count_slide]

def Stable (d : Cell) (P : ℕ → Test → ℕ) : Prop :=
  ∀ n z, P (n+2) z + P n (back d z) = P (n+1) z + P (n+1) (back d z)

theorem Stable.agree {d : Cell} {P Q : ℕ → Test → ℕ}
    (hP : Stable d P) (hQ : Stable d Q)
    (h₀ : ∀ z, P 0 z = Q 0 z) (h₁ : ∀ z, P 1 z = Q 1 z) :
    ∀ n z, P n z = Q n z := by
  have aux (n : ℕ) : (∀ z, P n z = Q n z) ∧ (∀ z, P (n+1) z = Q (n+1) z) := by
    induction n with
    | zero => exact ⟨h₀,h₁⟩
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      intro z
      have a := hP n z
      rw [ih.1,ih.2,ih.2] at a
      exact Nat.add_right_cancel (a.trans (hQ n z).symm)
  exact fun n => (aux n).1

theorem goal_x (w h g d : ℕ) :
    Stable (d,0) (fun n => goal (w+d*n) h g) := by
  intro n z
  cases z with
  | none => rfl
  | some p =>
    simp only [goal,back,Int.sub_zero,Nat.mul_add,Nat.mul_one,Nat.mul_two]
    split_ifs <;> omega

theorem goal_y (w h g d : ℕ) :
    Stable (0,d) (fun n => goal w (h+d*n) g) := by
  intro n z
  cases z with
  | none => rfl
  | some p =>
    simp only [goal,back,Int.sub_zero,Nat.mul_add,Nat.mul_one,Nat.mul_two]
    split_ifs <;> omega

def roll (d : Cell) (B : Bag) : ℕ → Bag
  | 0 => B
  | n+1 => slide d (roll d B n)

def copies (d : Cell) (C : Bag) : ℕ → Bag
  | 0 => []
  | n+1 => C ++ slide d (copies d C n)

def extend (d : Cell) (A B C : Bag) (n : ℕ) :=
  A ++ roll d B n ++ copies d C n

theorem extend_stable (d : Cell) (A B C : Bag) :
    Stable d (fun n => score (extend d A B C n)) := by
  intro n z
  simp only [extend, score_append, roll, copies, score_slide]
  omega

lemma stable_append {d : Cell} {P Q : ℕ → Bag}
    (hp : Stable d (fun n => score (P n))) (hq : Stable d (fun n => score (Q n))) :
    Stable d (fun n => score (P n ++ Q n)) := by
  intro n z
  simp only [score_append]
  have a := hp n z
  have b := hq n z
  dsimp only at a b
  omega

lemma stable_slide {d : Cell} {P : ℕ → Bag}
    (hp : Stable d (fun n => score (P n))) (e : Cell) :
    Stable d (fun n => score (slide e (P n))) := by
  intro n z
  have comm : back e (back d z) = back d (back e z) := by
    cases z with
    | none => rfl
    | some p => simp only [back,Option.some.injEq,Prod.mk.injEq]; constructor <;> omega
  simp only [score_slide,comm]
  exact hp n (back e z)

theorem stable_extend {d : Cell} {P Q R : ℕ → Bag}
    (hp : Stable d (fun n => score (P n))) (hq : Stable d (fun n => score (Q n)))
    (hr : Stable d (fun n => score (R n))) (e : Cell) (j : ℕ) :
    Stable d (fun n => score (extend e (P n) (Q n) (R n) j)) := by
  have hroll : Stable d (fun n => score (roll e (Q n) j)) := by
    induction j with
    | zero => exact hq
    | succ j ih => exact stable_slide ih e
  have hcopies : Stable d (fun n => score (copies e (R n) j)) := by
    clear hroll
    induction j with
    | zero => exact fun _ _ => rfl
    | succ j ih => exact stable_append hr (stable_slide ih e)
  exact stable_append (stable_append hp hroll) hcopies

end Cube12
