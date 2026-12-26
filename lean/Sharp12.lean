import Strip6
import Cube12

/-! Compatibility between the two encodings of ordinary cube nets.
The first certificate proves the exact optimum for widths 6 and heights divisible by 6.
The second constructs packings for all rectangles. -/

namespace Cube12

lemma legal_strip {t : Tile} (h : Legal t) : Strip6.Legal t := by
  obtain ⟨s,hs,a,b,c,u,rfl⟩ := h
  have hb (q : Bool) : q ∈ Strip6.bits := by cases q <;> decide
  refine ⟨s.map (Strip6.orient a b c),?_,u,rfl⟩
  exact List.mem_flatMap.mpr ⟨s,hs,List.mem_flatMap.mpr ⟨a,hb a,
    List.mem_flatMap.mpr ⟨b,hb b,List.mem_map.mpr ⟨c,hb c,rfl⟩⟩⟩⟩

theorem sharp : IsLeast {n : ℕ | ∀ w h : ℕ, 2 ≤ w → 2 ≤ h →
    ∃ ts : List Tile, Packing ts ∧ unionOf ts ⊆ rect w h ∧
      (rect w h \ unionOf ts).card ≤ n} 12 := by
  refine ⟨twelve,?_⟩
  intro d hd
  obtain ⟨ts,hp,hi,hg⟩ := hd 6 6 (by decide) (by decide)
  have hp' : Strip6.Packing ts := ⟨fun t ht => legal_strip (hp.1 t ht),hp.2⟩
  have hl : 12 ≤ (rect 6 6 \ unionOf ts).card :=
    Strip6.lower (k := 1) (by decide) hp' hi
  exact hl.trans hg

end Cube12

#print axioms Cube12.legal_strip
#print axioms Cube12.sharp
