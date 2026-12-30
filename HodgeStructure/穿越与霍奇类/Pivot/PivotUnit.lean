import PivotProjection

namespace Pivot
variable {R k : Type*} [CommRing R] [CommRing k] {P : Supply R}
variable {u v w : Pt R} {π : R →+* k} {m a b : R}

theorem finish_side (h : sound P m a b) (g : ∀ t, side P t)
    (ua : IsUnit a) (z : P.hit m 0 0 0) : covers P m a b := by
  intro x y v c ht
  obtain ⟨d,hd⟩ := g ⟨y,v,c⟩
  change P.hit d y v c at hd
  have hp : m ∣ a*(x-d) := by
    simpa [legal] using gap ht (h hd)
  obtain ⟨f,hf⟩ := div_unit ua hp
  apply rewrite_hit (P.plus hd (P.scale f z))
  · linear_combination -hf
  · ring
  · ring
  · ring

theorem extend_rows (h : test π) (hu : side P u) (hv : side P v) (hw : side P w)
    (q t e l : k) (he : IsUnit e) (hl : IsUnit l)
    (u1 : reduce π u=⟨1,q,0⟩) (v1 : reduce π v=⟨0,t,e⟩)
    (w1 : reduce π w=⟨0,l,0⟩) : ∀ t, side P t := by
  apply side_full hu hv hw
  apply lift_full h
  rw [u1,v1,w1]
  have eq : det (⟨1,q,0⟩ : Pt k) ⟨0,t,e⟩ ⟨0,l,0⟩ = -(e*l) := by
    simp [det]
  rw [eq]
  exact (he.mul hl).neg

end Pivot
