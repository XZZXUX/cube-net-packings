import Cube12.Cases

namespace Cube12

/-- Every rectangle with both sides at least two admits a disjoint packing by the
eleven types of cube nets that leaves at most twelve cells uncovered. -/
theorem twelve (w h : ℕ) (hw : 2 ≤ w) (hh : 2 ≤ h) :
    ∃ ts : List Tile, Packing ts ∧ unionOf ts ⊆ rect w h ∧
      (rect w h \ unionOf ts).card ≤ 12 := by
  obtain ⟨g,hg,ts,hp,hs,he⟩ := universal w h hw hh
  exact ⟨ts,hp,hs,by omega⟩

end Cube12

#print axioms Cube12.shapes_size
#print axioms Cube12.Fits.swap
#print axioms Cube12.places_legal
#print axioms Cube12.sites_length
#print axioms Cube12.exact_fits
#print axioms Cube12.score_slide
#print axioms Cube12.Stable.agree
#print axioms Cube12.goal_x
#print axioms Cube12.goal_y
#print axioms Cube12.extend_stable
#print axioms Cube12.stable_extend
#print axioms Cube12.visit_ok
#print axioms Cube12.check_sound
#print axioms Cube12.one_direction
#print axioms Cube12.four_checks
#print axioms Cube12.cover_2_2
#print axioms Cube12.cover_3_2
#print axioms Cube12.cover_4_2
#print axioms Cube12.cover_5_2
#print axioms Cube12.cover_6_2
#print axioms Cube12.cover_7_2
#print axioms Cube12.cover_2_3
#print axioms Cube12.cover_3_3
#print axioms Cube12.cover_4_3
#print axioms Cube12.cover_5_3
#print axioms Cube12.cover_6_3
#print axioms Cube12.cover_7_3
#print axioms Cube12.cover_2_4
#print axioms Cube12.cover_3_4
#print axioms Cube12.cover_4_4
#print axioms Cube12.cover_5_4
#print axioms Cube12.cover_6_4
#print axioms Cube12.cover_7_4
#print axioms Cube12.cover_2_5
#print axioms Cube12.cover_3_5
#print axioms Cube12.cover_4_5
#print axioms Cube12.cover_5_5
#print axioms Cube12.cover_6_5
#print axioms Cube12.cover_7_5
#print axioms Cube12.cover_2_6
#print axioms Cube12.cover_3_6
#print axioms Cube12.cover_4_6
#print axioms Cube12.cover_5_6
#print axioms Cube12.cover_6_6
#print axioms Cube12.cover_7_6
#print axioms Cube12.cover_7_7
#print axioms Cube12.cover_8_7
#print axioms Cube12.cover_8_8
#print axioms Cube12.cover_9_7
#print axioms Cube12.cover_9_8
#print axioms Cube12.cover_9_9
#print axioms Cube12.cover_10_7
#print axioms Cube12.cover_10_8
#print axioms Cube12.cover_10_9
#print axioms Cube12.cover_10_10
#print axioms Cube12.cover_11_7
#print axioms Cube12.cover_11_8
#print axioms Cube12.cover_11_9
#print axioms Cube12.cover_11_10
#print axioms Cube12.cover_11_11
#print axioms Cube12.cover_12_7
#print axioms Cube12.cover_12_8
#print axioms Cube12.cover_12_9
#print axioms Cube12.cover_12_10
#print axioms Cube12.cover_12_11
#print axioms Cube12.cover_12_12
#print axioms Cube12.cover_13_13
#print axioms Cube12.short_side
#print axioms Cube12.sevens
#print axioms Cube12.large
#print axioms Cube12.universal
#print axioms Cube12.twelve
