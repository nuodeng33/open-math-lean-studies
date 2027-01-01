import ThickSignal

/-! Comparison square at the first surviving Ext degree. The geometric
inputs are kept visible: two bijections and the lower injection. -/
namespace ThickTransfer

variable {U V U' V' : Type*}

theorem lift (u : U → V) (v : U' → V') (i : U → U') (j : V → V')
    (h : ∀ x, v (i x) = j (u x)) (hu : Function.Bijective u)
    (hj : Function.Bijective j) (hv : Function.Injective v) :
    Function.Bijective i := by
  constructor
  · intro x y hxy
    apply hu.1
    apply hj.1
    rw [←h,←h,hxy]
  · intro y
    obtain ⟨a,ha⟩ := hj.2 (v y)
    obtain ⟨x,hx⟩ := hu.2 a
    exact ⟨x,hv (by rw [h,hx,ha])⟩

theorem locate {J R M A B : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (u : U → V) (v : U' → V')
    (i : U → U') (j : V → V')
    (h : ∀ x, v (i x) = j (u x)) (hu : Function.Bijective u)
    (hj : Function.Bijective j) (hv : Function.Injective v)
    (res : U → A) (red : U' → B) (localMap : A →ₗ[R] B)
    (compat : ∀ x, localMap (res x) = red (i x))
    (ρ : M →ₗ[R] B) (f : R) (θ : M) (source : U') (fiber : red source = ρ θ) (b t : ℕ)
    (I : ℕ → R → Prop) (W : J → R → Prop)
    (hunit : ¬ I t 1)
    (hker : ∀ x, ρ x = 0 → f^b • x = 0)
    (hθ : ∀ y, y • θ = 0 → I (t+2*b) y)
    (step : ∀ a y, I (a+1) (y*f) → I a y)
    (kill : ∀ x : A, ∀ g, (∀ w, W w g) → (g * f^b) • x = 0) :
    ∃! x : U, i x = source ∧ Nonempty J ∧ (∀ g, (∀ w, W w g) → I t g) := by
  have hi := lift u v i j h hu hj hv
  obtain ⟨x,hx⟩ := hi.2 source
  refine ⟨x,⟨hx,?_⟩,fun y hy => hi.1 (hy.1.trans hx.symm)⟩
  apply ThickSignal.branch ρ f θ b t I W hunit hker hθ step
  intro g hg
  rw [←fiber,←hx,←compat,←map_smul,kill (res x) g hg,map_zero]

end ThickTransfer
