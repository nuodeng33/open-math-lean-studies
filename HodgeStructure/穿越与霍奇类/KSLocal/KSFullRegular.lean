import KSFullKoszulPair

namespace KSKoszul
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem zeroIdeal (g : R × R) : ideal g (0:M) := ⟨0,0,by simp⟩

theorem ideal_add {g : R × R} {x y : M} (hx : ideal g x) (hy : ideal g y) :
    ideal g (x+y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  exact ⟨a+c,b+d,by simp only [smul_add]; abel⟩

theorem ideal_sub {g : R × R} {x y : M} (hx : ideal g x) (hy : ideal g y) :
    ideal g (x-y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  exact ⟨a-c,b-d,by simp only [smul_sub]; abel⟩

theorem ideal_scale {g : R × R} {x : M} (r : R) (h : ideal g x) : ideal g (r • x) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨r • a,r • b,by rw [smul_add,smul_comm r g.1,smul_comm r g.2]⟩

theorem Dideal (g : R × R) (x : Box M) : ideal g (D g x 3) :=
  ⟨-x 1,-x 2,by simp [D,sub_eq_add_neg]⟩

theorem Dzero (g : R × R) : D g (0:Box M) = 0 := by
  funext i
  fin_cases i <;> simp [D]

theorem Dneg (g : R × R) (x : Box M) : D g (-x) = -D g x := by
  rw [←neg_one_smul R x,scaleD,neg_one_smul]

theorem coboundary {g : R × R} (h : Regular g M) (x : Box M)
    (hx : D g x = 0) (hb : ideal g (x 3)) : ∃ u, D g u = x := by
  obtain ⟨u,hu⟩ := normal h _ hx
  obtain ⟨v,hv⟩ := (quotient g _).mpr hb
  exact ⟨u+v,by rw [plusD,hv]; exact hu.symm⟩

/-- The second pair is taken on the quotient by the first two
parameters. The last condition is regularity of f₂ modulo g₁,g₂,f₁. -/
structure Sequence (f g : R × R) (M : Type*) [AddCommGroup M] [Module R M] : Prop where
  start : Regular g M
  third : ∀ x : M, ideal g (f.1 • x) → ideal g x
  fourth : ∀ x y : M, ideal g (f.2 • x - f.1 • y) → ∃ z, ideal g (x-f.1 • z)

variable {f g : R × R}

theorem relative (h : Sequence f g M) (u v : M) (e : ideal g (f.1 • u + f.2 • v)) :
    ∃ t, ideal g (u+f.2 • t) ∧ ideal g (v-f.1 • t) := by
  have a : ideal g (f.2 • v - f.1 • (-u)) := by
    rw [smul_neg,sub_neg_eq_add,add_comm]
    exact e
  obtain ⟨t,ht⟩ := h.fourth _ _ a
  refine ⟨t,h.third _ ?_,ht⟩
  have r := ideal_sub e (ideal_scale f.2 ht)
  rw [smul_add,smul_comm f.1 f.2]
  convert r using 1
  simp only [smul_sub]
  abel

theorem clearTop (h : Sequence f g M) (x : Both M) (hx : product f g x = 0) :
    ∃ z : Both M, (x-product f g z) 0 = 0 := by
  have h₀ : -D g (x 0) = 0 := congrFun hx 0
  have h₂ : f.1 • x 0 + D g (x 2) = 0 := congrFun hx 2
  rw [neg_eq_zero] at h₀
  have e : ideal g (x 0 3) := by
    apply h.third
    have a : f.1 • x 0 3 + D g (x 2) 3 = 0 := congrFun h₂ 3
    rw [eq_neg_of_add_eq_zero_left a,←zero_sub]
    exact ideal_sub (zeroIdeal _) (Dideal _ _)
  obtain ⟨u,hu⟩ := coboundary h.start _ h₀ e
  refine ⟨![-u,0,0,0],?_⟩
  change x 0 - - D g (-u) = 0
  rw [Dneg,neg_neg,hu,sub_self]

end KSKoszul
