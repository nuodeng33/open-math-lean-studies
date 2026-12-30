import TransitWhole

namespace Transit
variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {D : Submodule ℤ V} {x : V} {m n : ℤ}

theorem plane_of_slot (h : slot Q D x m) : hasPlane (lattice Q D x m) := by
  obtain ⟨u,hu,y,hy,⟨t,ht⟩,a,b,hb⟩ := h
  let U : Whole D := (1,⟨u,hu⟩,t)
  let W : Whole D := (0,⟨b • y,D.smul_mem b hy⟩,-a)
  apply (plane_iff _).mpr
  refine ⟨U,W,?_,?_⟩
  · simp [lattice,vec,U,ht]
  · simp only [lattice,vec,U,W,zero_smul,one_smul,zero_add]
    rw [b_mul]
    linear_combination hb

theorem slot_of_plane {p : ℕ} [Fact p.Prime] (d : (p:ℤ) ∣ m)
    (h : hasPlane (lattice Q D x m)) : slot Q D x p := by
  obtain ⟨u,v,hq,hb⟩ := (plane_iff _).mp h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr d
  have h1 : (Q.q (vec D x u) : ZMod p)=0 := by
    have eq : Q.q (vec D x u)=m*u.1*u.2.2 := sub_eq_zero.mp hq
    simp [eq,hz]
  have h2 : (Q.b (vec D x u) (vec D x v) : ZMod p)≠0 := by
    have eq : Q.b (vec D x u) (vec D x v)=1+m*(u.1*v.2.2+v.1*u.2.2) :=
      sub_eq_iff_eq_add.mp hb
    simp [eq,hz]
  exact homogeneous u.2.1.property v.2.1.property h1 h2

end Transit
