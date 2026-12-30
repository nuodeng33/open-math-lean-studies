import PivotLast

namespace Pivot
variable {R : Type*} [CommRing R] {P : Supply R} {u v w : Pt R}

theorem front_linear (hu : front P u) (hv : front P v) (hw : front P w)
    (a b c : R) : front P (lin a b c u v w) := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  obtain ⟨z,hz⟩ := hw
  exact ⟨_,P.plus (P.plus (P.scale a hx) (P.scale b hy)) (P.scale c hz)⟩

theorem front_full (hu : front P u) (hv : front P v) (hw : front P w)
    (hf : full u v w) : ∀ t, front P t := by
  intro t
  obtain ⟨a,b,c,ht⟩ := hf t
  rw [←ht]
  exact front_linear hu hv hw a b c

theorem side_linear (hu : side P u) (hv : side P v) (hw : side P w)
    (a b c : R) : side P (lin a b c u v w) := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  obtain ⟨z,hz⟩ := hw
  exact ⟨_,P.plus (P.plus (P.scale a hx) (P.scale b hy)) (P.scale c hz)⟩

theorem side_full (hu : side P u) (hv : side P v) (hw : side P w)
    (hf : full u v w) : ∀ t, side P t := by
  intro t
  obtain ⟨a,b,c,ht⟩ := hf t
  rw [←ht]
  exact side_linear hu hv hw a b c

end Pivot
