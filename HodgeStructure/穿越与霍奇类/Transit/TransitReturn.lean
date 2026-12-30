import TransitThree

namespace Transit
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable {Q : Form k V} {D : Submodule k V} {x : V}

theorem to_chart (h : anywhere Q D x) : good Q D x := by
  obtain ⟨t,n,hn,hq,hd⟩ := h
  by_cases ht : t=0
  · subst t
    simp only [zero_smul,zero_add] at hq hd
    rcases hd with h | ⟨y,hy,hd⟩
    · exact radial hn hq h
    · exact at_origin hn hq hy hd x
  · rcases hd with h | ⟨y,hy,hd⟩
    · exact affine_change ht hn hq hn (find_column ht hq h)
    · exact affine_change ht hn hq hy hd

theorem smooth_iff : anywhere Q D x ↔ good Q D x :=
  ⟨to_chart,at_one⟩

theorem no_root (hx : ∀ u ∈ D, Q.b x u=0) (e : Q.q x=0)
    (h : ∀ n ∈ D, Q.q n=0 → ∀ y ∈ D, Q.b n y=0) : ¬anywhere Q D x := by
  intro hs
  obtain ⟨n,hn,hq,y,hy,hd⟩ := to_chart hs
  rw [Q.sum,e,hx n hn,zero_add,zero_add] at hq
  rw [Q.add,hx y hy,h n hn hq y hy,zero_add] at hd
  exact hd rfl

end Transit
