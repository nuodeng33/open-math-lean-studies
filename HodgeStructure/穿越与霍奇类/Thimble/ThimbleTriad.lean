import ThimbleSheet

namespace Thimble

variable {H R S G : Type*} [AddCommGroup H] [AddCommGroup R] [Group G]

variable (p : Probe G H) {K : S → Type*} [∀ s, AddCommGroup (K s)]
    (q : ∀ s, K s →+ H) (χ : ∀ s, K s →+ R)

variable {U W Z : Type*} [AddCommGroup U] [AddCommGroup W] [AddCommGroup Z]

theorem no_boundary (tr : transport p q χ) (h : simultaneous p q χ)
    (s : S) (δ : H →+ U) (cycle : ∀ x, δ (q s x) = 0) (x : H) : δ x = 0 := by
  obtain ⟨y,rfl⟩ := onto_relative p q χ tr h s x
  exact cycle y

theorem lower_iso (tr : transport p q χ) (h : simultaneous p q χ)
    (s : S) (δ : H →+ U) (cycle : ∀ x, δ (q s x) = 0)
    (f : U →+ W) (ker : ∀ u, f u = 0 → ∃ x, δ x = u) (surj : Function.Surjective f) :
    Function.Bijective f := by
  refine ⟨?_,surj⟩
  intro u v he
  obtain ⟨x,hx⟩ := ker (u-v) (by rw [map_sub,he,sub_self])
  exact sub_eq_zero.mp (hx.symm.trans (no_boundary p q χ tr h s δ cycle x))

theorem avoid (tr : transport p q χ) (h : simultaneous p q χ)
    (s : S) (bd : H →+ U) (i : W →+ U)
    (lift : ∀ y, ∃ w, i w = bd (q s y)) (x : H) : ∃ w, i w = bd x := by
  obtain ⟨y,rfl⟩ := onto_relative p q χ tr h s x
  exact lift y

theorem restrict_zero (tr : transport p q χ) (h : simultaneous p q χ)
    (s : S) (bd : H →+ U) (i : W →+ U)
    (lift : ∀ y, ∃ w, i w = bd (q s y))
    (r : U →+ Z) (top : ∀ w, r (i w) = 0) (x : H) : r (bd x) = 0 := by
  obtain ⟨w,hw⟩ := avoid p q χ tr h s bd i lift x
  rw [← hw,top]

theorem primitive_vanishes {T : Type*} [AddCommGroup T] (tr : transport p q χ)
    (h : simultaneous p q χ) (s : S) (bd : H →+ U) (i : W →+ U)
    (lift : ∀ y, ∃ w, i w = bd (q s y)) (r : U →+ Z) (top : ∀ w, r (i w) = 0)
    (ambient : U →+ T) (covers : ∀ z, ambient z = 0 → ∃ x, bd x = z)
    {z : U} (hz : ambient z = 0) : r z = 0 := by
  obtain ⟨x,rfl⟩ := covers z hz
  exact restrict_zero p q χ tr h s bd i lift r top x

end Thimble
