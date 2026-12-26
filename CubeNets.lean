import Sharp12
import Mathlib.Data.Nat.Find

/-!
# A sharp bound for packing cube nets in rectangles

A single vocabulary for the two statements in Section 5 of Demaine et al.
The input shapes are the eleven entries of Cube12.standard. Every tile may
independently be translated and acted on by any signed coordinate permutation.
-/
namespace CubeNets
open Cube12

/-- The strip automaton ranges over exactly the same placements as the templates. -/
theorem legal_iff (t : Tile) : Strip6.Legal t ↔ Legal t := by
  refine ⟨?_, legal_strip⟩
  rintro ⟨f,hf,u,rfl⟩
  obtain ⟨s,hs,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨a,_,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨b,_,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hf
  exact ⟨s,hs,a,b,c,u,rfl⟩

theorem packing_iff (ts : List Tile) : Strip6.Packing ts ↔ Packing ts := by
  simp only [Strip6.Packing, Packing, legal_iff]

theorem rectangle_eq (k : ℕ) : Strip6.rectangle k = rect 6 (6*k) := by
  ext p
  simp only [Strip6.rect_mem, rect_mem, Nat.cast_mul, Nat.cast_ofNat]

/-- Empty packing ensures that the minimum is defined for every board. -/
theorem attainable (w h : ℕ) : ∃ g, Fits w h g := by
  refine ⟨(rect w h).card, [], ?_, ?_, ?_⟩
  · simp [Packing]
  · simp [unionOf]
  · simp [unionOf]

open scoped Classical in
noncomputable def H (w h : ℕ) : ℕ := Nat.find (attainable w h)

theorem optimum (w h : ℕ) : IsLeast {g | Fits w h g} (H w h) := by
  classical
  exact ⟨Nat.find_spec (attainable w h), fun _ hg => Nat.find_min' (attainable w h) hg⟩

/-- Question 1. Every pair of integer sides at least two is covered. -/
theorem upper (w h : ℕ) (hw : 2 ≤ w) (hh : 2 ≤ h) : H w h ≤ 12 := by
  obtain ⟨g,hg,hf⟩ := universal w h hw hh
  exact le_trans ((optimum w h).2 hf) hg

/-- Conjecture 1 in the same model as the upper bound. -/
theorem strip (k : ℕ) (hk : 0 < k) : H 6 (6*k) = 12 := by
  have hmin : IsLeast {g | Fits 6 (6*k) g} 12 := by
    simpa only [Fits, packing_iff, rectangle_eq, Strip6.unionOf, unionOf] using
      Strip6.minimum k hk
  exact (optimum _ _).unique hmin

/-- The equivalent statement about the largest number of nets. -/
theorem max_nets (k : ℕ) (hk : 0 < k) :
    IsGreatest {n : ℕ | ∃ ts : List Tile, Packing ts ∧ unionOf ts ⊆ rect 6 (6*k) ∧
      ts.length = n} (6*k-2) := by
  simpa only [packing_iff, rectangle_eq, Strip6.unionOf, unionOf] using Strip6.max_nets k hk

/-- The worst optimum is attained, for example on a 6 by 6 board. -/
theorem sharp : IsGreatest {g | ∃ w h : ℕ, 2 ≤ w ∧ 2 ≤ h ∧ H w h = g} 12 := by
  refine ⟨⟨6,6,by decide,by decide,strip 1 (by decide)⟩,?_⟩
  rintro g ⟨w,h,hw,hh,rfl⟩
  exact upper w h hw hh

theorem example_6_18 : H 6 18 = 12 := strip 3 (by decide)

/-- Both main results, with a single definition of the optimization problem. -/
theorem paper :
    (∀ w h : ℕ, 2 ≤ w → 2 ≤ h → H w h ≤ 12) ∧
    (∀ k : ℕ, 0 < k → H 6 (6*k) = 12) ∧
    IsGreatest {g | ∃ w h : ℕ, 2 ≤ w ∧ 2 ≤ h ∧ H w h = g} 12 :=
  ⟨upper, strip, sharp⟩

end CubeNets

#print axioms CubeNets.legal_iff
#print axioms CubeNets.packing_iff
#print axioms CubeNets.rectangle_eq
#print axioms CubeNets.attainable
#print axioms CubeNets.optimum
#print axioms CubeNets.upper
#print axioms CubeNets.strip
#print axioms CubeNets.max_nets
#print axioms CubeNets.sharp
#print axioms CubeNets.example_6_18
#print axioms CubeNets.paper

