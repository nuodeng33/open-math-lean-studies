import ThimbleIntegral
namespace Thimble

variable {H R S G : Type*} [AddCommGroup H] [AddCommGroup R] [Group G]

variable {E D A B : Type*} [AddCommGroup E] [AddCommGroup D]
    [AddCommGroup A] [AddCommGroup B]

variable (a : E →+ D) (b : E →+ B)

theorem lift_equal (kill : ∀ x, a x = 0 → b x = 0)
    {x y : E} (he : a x = a y) : b x = b y := by
  have hw := kill (x-y) (by rw [map_sub,he,sub_self])
  exact sub_eq_zero.mp ((map_sub b _ _).symm.trans hw)

theorem factor (ha : Function.Surjective a) (kill : ∀ x, a x = 0 → b x = 0) :
    ∃! f : D →+ B, ∀ x, f (a x) = b x := by
  choose s hs using ha
  have h : ∀ x, b (s (a x)) = b x := fun x => lift_equal a b kill (hs (a x))
  let f : D →+ B :=
    { toFun := fun y => b (s y)
      map_zero' := by simpa using h 0
      map_add' := by
        intro x y
        have he : a (s (x+y)) = a (s x + s y) := by rw [hs,map_add,hs,hs]
        exact (lift_equal a b kill he).trans (map_add _ _ _) }
  refine ⟨f,h,?_⟩
  intro g hg
  ext d
  exact (congrArg g (hs d).symm).trans ((hg (s d)).trans ((h (s d)).symm.trans (congrArg f (hs d))))

theorem exact_division (ha : Function.Surjective a) (kill : ∀ x, a x = 0 → b x = 0)
    (i : A →+ E) (h : A →+ D) (m : ℕ) (formula : ∀ x, a (i x) = m • h x) :
    ∃ f : D →+ B, (∀ x, f (a x) = b x) ∧ ∀ x, b (i x) = m • f (h x) := by
  obtain ⟨f,hf,_⟩ := factor a b ha kill
  exact ⟨f,hf,fun x => by rw [← hf,formula,map_nsmul]⟩

variable (p : Probe G H) {K : S → Type*} [∀ s, AddCommGroup (K s)]
    (q : ∀ s, K s →+ H) (χ : ∀ s, K s →+ R)

theorem ambient_division {W : Type*} [AddCommGroup W]
    (tr : transport p q χ) (seed : simultaneous p q χ)
    (s : S) (bd : H →+ E) (inc : W →+ E)
    (lift : ∀ y, ∃ w, inc w = bd (q s y)) (top : ∀ w, b (inc w) = 0)
    (ha : Function.Surjective a) (covers : ∀ z, a z = 0 → ∃ x, bd x = z)
    (i : A →+ E) (h : A →+ D) (m : ℕ) (formula : ∀ x, a (i x) = m • h x) :
    ∃ f : D →+ B, (∀ x, f (a x) = b x) ∧ ∀ x, b (i x) = m • f (h x) :=
  exact_division a b ha
    (fun _ hz => primitive_vanishes p q χ tr seed s bd inc lift b top a covers hz)
    i h m formula

end Thimble
