import PivotConic

namespace Pivot
variable {R k : Type*} [CommRing R] [CommRing k]
variable {π : R →+* k} {s t z c d e : k} {a b f g : Pt R}

def quad (p q u v : Pt R) : Prop :=
  full (diff p q) (diff u v) (diff u p)

theorem four_span (h : test π) (hd : 4*(d-c) = -1) (he : 8*e=1)
    (ha : reduce π a = graphPt s t z c 1)
    (hb : reduce π b = graphPt s t z c (-1))
    (hf : reduce π f = graphPt s t (z+e) d 1)
    (hg : reduce π g = graphPt s t (z+e) d (-1)) :
    quad a b f g := by
  apply lift_full h
  rw [reduce_sub,reduce_sub,reduce_sub,ha,hb,hf,hg,layout]
  exact unit_change hd he

theorem four_sharp [Nontrivial R] (h : test π) (hd : 4*(d-c) = -1) (he : 8*e=1)
    (ha : reduce π a = graphPt s t z c 1)
    (hb : reduce π b = graphPt s t z c (-1))
    (hf : reduce π f = graphPt s t (z+e) d 1)
    (hg : reduce π g = graphPt s t (z+e) d (-1)) :
    quad a b f g ∧ ∀ u v w : Pt R, ¬triple u v w :=
  ⟨four_span h hd he ha hb hf hg, three_fail⟩

theorem fixed_z [Nontrivial R] {u v w : Pt R}
    (a : u.z=0) (b : v.z=0) (c : w.z=0) : ¬full u v w := by
  intro h
  obtain ⟨x,y,z,hz⟩ := h ⟨0,0,1⟩
  have h1 := congrArg Pt.z hz
  simp [lin,a,b,c] at h1

end Pivot
