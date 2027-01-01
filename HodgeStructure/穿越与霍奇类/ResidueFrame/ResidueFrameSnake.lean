import ResidueFrameRank

namespace ResidueFrame

variable {V : Type*} [AddCommGroup V] {D E : Ser V →+ Ser V} {f g : V →+ V}

theorem exact_series (hd : onFront f D) (he : onFront g E)
    (hg : follow f g) (bh : boundary D E) : follow D E := by
  let A := {x : Ser V // E x=0}
  have h (x : A) : ∃ y, ∃ z : A, x.val=D (unitAt y)+shift z.val := by
    obtain ⟨y,z,hz,e⟩ := first_step hd he hg bh x.property
    exact ⟨y,⟨z,hz⟩,e⟩
  choose a b hb using h
  have hc (i : ℕ) (x : A) : D (seriesSolution a b x) i=x.val i := by
    induction i generalizing x with
    | zero =>
      have ha := congrFun (hb x) 0
      rw [fold_series,map_add,hd.1]
      exact ha.symm
    | succ i ih =>
      have ha := congrFun (hb x) (i+1)
      rw [fold_series,map_add,hd.1]
      simp only [Pi.add_apply,shift] at ha ⊢
      rw [ih]
      exact ha.symm
  intro x hx
  exact ⟨seriesSolution a b ⟨x,hx⟩,funext (fun i => hc i ⟨x,hx⟩)⟩

theorem exact_quotient {W : Type*} [AddCommGroup W] {D E : V →+ V} {p : V →+ W}
    {d e : W →+ W} (t : V → V)
    (ht : ∀ x, t x=0 → x=0) (hc : ∀ x, t (D x)=D (t x))
    (hc' : ∀ x, t (E x)=E (t x)) (hk : ∀ x, p x=0 → ∃ y, x=t y)
    (ha : ∀ x, p (t x)=0) (hs : Function.Surjective p)
    (hd : ∀ x, p (D x)=d (p x)) (he : ∀ x, p (E x)=e (p x))
    (hde : follow D E) (hed : follow E D) (h0 : boundary E D) : follow d e := by
  intro x hx
  obtain ⟨v,rfl⟩ := hs x
  obtain ⟨w,hw⟩ := hk _ ((he v).trans hx)
  obtain ⟨u,hu⟩ := hed w (ht _ ((hc w).trans (by rw [← hw,h0])))
  obtain ⟨z,hz⟩ := hde (v-t u) (by
    rw [map_sub,hw,← hu]
    exact sub_eq_zero.mpr (hc' u))
  exact ⟨p z,by rw [← hd,hz,map_sub,ha,sub_zero]⟩

end ResidueFrame
