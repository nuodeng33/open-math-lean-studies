import TransitCone

namespace Transit
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable {Q : Form k V} {D : Submodule k V} {x : V}

theorem read_plane (h : hasPlane (extended Q D x)) : anywhere Q D x := by
  obtain ⟨u,v,hq,hb⟩ := (plane_iff _).mp h
  change Q.q (collapse D x u) = 0 at hq
  change Q.b (collapse D x u) (collapse D x v) = 1 at hb
  refine ⟨u.1,_,u.2.1.property,hq,?_⟩
  unfold collapse at hb
  by_cases hx : Q.b (u.1 • x+u.2.1.val) x=0
  · rw [b_add Q _ (v.1 • x),b_mul,hx,mul_zero,zero_add] at hb
    exact Or.inr ⟨_,v.2.1.property, hb ▸ one_ne_zero⟩
  · exact Or.inl hx

theorem write_plane (h : good Q D x) : hasPlane (extended Q D x) := by
  obtain ⟨n,hn,hq,y,hy,hb⟩ := h
  let u : Extension D := (1,⟨n,hn⟩,0)
  let v : Extension D := (0,⟨y,hy⟩,0)
  apply (plane_iff _).mpr
  refine ⟨u,(Q.b (x+n) y)⁻¹ • v,?_,?_⟩
  · simpa [extended,collapse,u] using hq
  · rw [b_mul]
    simpa [extended,collapse,u,v] using inv_mul_cancel₀ hb

theorem exact_local : hasPlane (extended Q D x) ↔ good Q D x :=
  ⟨fun h => to_chart (read_plane h),write_plane⟩

end Transit
