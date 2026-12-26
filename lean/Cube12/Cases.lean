import Cube12.Line2
import Cube12.Line3
import Cube12.Line4
import Cube12.Line5
import Cube12.Line6
import Cube12.Line7
import Cube12.Plane8
import Cube12.Plane9
import Cube12.Plane10
import Cube12.Plane11
import Cube12.Plane12
import Cube12.Plane13

namespace Cube12

/-! Residue representatives for the two sides of a rectangle. -/

lemma short_2 (a i : ℕ) (ha : 2 ≤ a) (hb : a ≤ 7) : Covers (a+6*i) 2 := by
  have he : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨4,by decide,cover_2_2 i⟩
  · exact ⟨6,by decide,cover_3_2 i⟩
  · exact ⟨8,by decide,cover_4_2 i⟩
  · exact ⟨10,by decide,cover_5_2 i⟩
  · exact ⟨12,by decide,cover_6_2 i⟩
  · exact ⟨8,by decide,cover_7_2 i⟩

lemma short_3 (a i : ℕ) (ha : 2 ≤ a) (hb : a ≤ 7) : Covers (a+6*i) 3 := by
  have he : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨6,by decide,cover_2_3 i⟩
  · exact ⟨9,by decide,cover_3_3 i⟩
  · exact ⟨12,by decide,cover_4_3 i⟩
  · exact ⟨9,by decide,cover_5_3 i⟩
  · exact ⟨6,by decide,cover_6_3 i⟩
  · exact ⟨9,by decide,cover_7_3 i⟩

lemma short_4 (a i : ℕ) (ha : 2 ≤ a) (hb : a ≤ 7) : Covers (a+6*i) 4 := by
  have he : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨8,by decide,cover_2_4 i⟩
  · exact ⟨6,by decide,cover_3_4 i⟩
  · exact ⟨10,by decide,cover_4_4 i⟩
  · exact ⟨8,by decide,cover_5_4 i⟩
  · exact ⟨6,by decide,cover_6_4 i⟩
  · exact ⟨10,by decide,cover_7_4 i⟩

lemma short_5 (a i : ℕ) (ha : 2 ≤ a) (hb : a ≤ 7) : Covers (a+6*i) 5 := by
  have he : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨10,by decide,cover_2_5 i⟩
  · exact ⟨9,by decide,cover_3_5 i⟩
  · exact ⟨8,by decide,cover_4_5 i⟩
  · exact ⟨7,by decide,cover_5_5 i⟩
  · exact ⟨6,by decide,cover_6_5 i⟩
  · exact ⟨11,by decide,cover_7_5 i⟩

lemma short_6 (a i : ℕ) (ha : 2 ≤ a) (hb : a ≤ 7) : Covers (a+6*i) 6 := by
  have he : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨12,by decide,cover_2_6 i⟩
  · exact ⟨12,by decide,cover_3_6 i⟩
  · exact ⟨12,by decide,cover_4_6 i⟩
  · exact ⟨12,by decide,cover_5_6 i⟩
  · exact ⟨12,by decide,cover_6_6 i⟩
  · exact ⟨12,by decide,cover_7_6 i⟩

lemma short_side {w h : ℕ} (hw : 2 ≤ w) (hh : 2 ≤ h) (hh6 : h ≤ 6) : Covers w h := by
  obtain ⟨a,i,ha,hb,rfl⟩ : ∃ a i : ℕ, 2 ≤ a ∧ a ≤ 7 ∧ w = a+6*i :=
    ⟨2+(w-2)%6,(w-2)/6,by omega,by omega,by omega⟩
  have he : h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact short_2 a i ha hb
  · exact short_3 a i ha hb
  · exact short_4 a i ha hb
  · exact short_5 a i ha hb
  · exact short_6 a i ha hb

lemma sevens (i j : ℕ) : Covers (7+6*i) (7+6*j) := by
  cases i with
  | zero => exact Covers.swap ⟨7,by decide,cover_7_7 j⟩
  | succ a =>
    cases j with
    | zero => exact ⟨7,by decide,cover_7_7 (a+1)⟩
    | succ b =>
      rw [show 7+6*(a+1) = 13+6*a by omega, show 7+6*(b+1) = 13+6*b by omega]
      exact ⟨7,by decide,cover_13_13 a b⟩

lemma tall_7 (a i j : ℕ) (ha : 7 ≤ a) (hb : a ≤ 12) : Covers (a+6*i) (7+6*j) := by
  have he : a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact sevens i j
  · exact ⟨8,by decide,cover_8_7 i j⟩
  · exact ⟨9,by decide,cover_9_7 i j⟩
  · exact ⟨10,by decide,cover_10_7 i j⟩
  · exact ⟨11,by decide,cover_11_7 i j⟩
  · exact ⟨12,by decide,cover_12_7 i j⟩

lemma tall_8 (a i j : ℕ) (ha : 7 ≤ a) (hb : a ≤ 12) : Covers (a+6*i) (8+6*j) := by
  have he : a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Covers.swap ⟨8,by decide,cover_8_7 j i⟩
  · exact ⟨10,by decide,cover_8_8 i j⟩
  · exact ⟨6,by decide,cover_9_8 i j⟩
  · exact ⟨8,by decide,cover_10_8 i j⟩
  · exact ⟨10,by decide,cover_11_8 i j⟩
  · exact ⟨12,by decide,cover_12_8 i j⟩

lemma tall_9 (a i j : ℕ) (ha : 7 ≤ a) (hb : a ≤ 12) : Covers (a+6*i) (9+6*j) := by
  have he : a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Covers.swap ⟨9,by decide,cover_9_7 j i⟩
  · exact Covers.swap ⟨6,by decide,cover_9_8 j i⟩
  · exact ⟨9,by decide,cover_9_9 i j⟩
  · exact ⟨6,by decide,cover_10_9 i j⟩
  · exact ⟨9,by decide,cover_11_9 i j⟩
  · exact ⟨12,by decide,cover_12_9 i j⟩

lemma tall_10 (a i j : ℕ) (ha : 7 ≤ a) (hb : a ≤ 12) : Covers (a+6*i) (10+6*j) := by
  have he : a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Covers.swap ⟨10,by decide,cover_10_7 j i⟩
  · exact Covers.swap ⟨8,by decide,cover_10_8 j i⟩
  · exact Covers.swap ⟨6,by decide,cover_10_9 j i⟩
  · exact ⟨10,by decide,cover_10_10 i j⟩
  · exact ⟨8,by decide,cover_11_10 i j⟩
  · exact ⟨12,by decide,cover_12_10 i j⟩

lemma tall_11 (a i j : ℕ) (ha : 7 ≤ a) (hb : a ≤ 12) : Covers (a+6*i) (11+6*j) := by
  have he : a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Covers.swap ⟨11,by decide,cover_11_7 j i⟩
  · exact Covers.swap ⟨10,by decide,cover_11_8 j i⟩
  · exact Covers.swap ⟨9,by decide,cover_11_9 j i⟩
  · exact Covers.swap ⟨8,by decide,cover_11_10 j i⟩
  · exact ⟨7,by decide,cover_11_11 i j⟩
  · exact ⟨12,by decide,cover_12_11 i j⟩

lemma tall_12 (a i j : ℕ) (ha : 7 ≤ a) (hb : a ≤ 12) : Covers (a+6*i) (12+6*j) := by
  have he : a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Covers.swap ⟨12,by decide,cover_12_7 j i⟩
  · exact Covers.swap ⟨12,by decide,cover_12_8 j i⟩
  · exact Covers.swap ⟨12,by decide,cover_12_9 j i⟩
  · exact Covers.swap ⟨12,by decide,cover_12_10 j i⟩
  · exact Covers.swap ⟨12,by decide,cover_12_11 j i⟩
  · exact ⟨12,by decide,cover_12_12 i j⟩

lemma large {w h : ℕ} (hw : 7 ≤ w) (hh : 7 ≤ h) : Covers w h := by
  obtain ⟨a,i,ha,hb,rfl⟩ : ∃ a i : ℕ, 7 ≤ a ∧ a ≤ 12 ∧ w = a+6*i :=
    ⟨7+(w-7)%6,(w-7)/6,by omega,by omega,by omega⟩
  obtain ⟨b,j,hc,hd,rfl⟩ : ∃ b j : ℕ, 7 ≤ b ∧ b ≤ 12 ∧ h = b+6*j :=
    ⟨7+(h-7)%6,(h-7)/6,by omega,by omega,by omega⟩
  have he : b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact tall_7 a i j ha hb
  · exact tall_8 a i j ha hb
  · exact tall_9 a i j ha hb
  · exact tall_10 a i j ha hb
  · exact tall_11 a i j ha hb
  · exact tall_12 a i j ha hb

theorem universal (w h : ℕ) (hw : 2 ≤ w) (hh : 2 ≤ h) : Covers w h := by
  by_cases b : h ≤ 6
  · exact short_side hw hh b
  by_cases a : w ≤ 6
  · exact (short_side hh hw a).swap
  exact large (by omega) (by omega)

end Cube12
