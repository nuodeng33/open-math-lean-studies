import JetCostPolynomial
namespace JetCost

variable {k D B : Type*} [Field k] [AddCommGroup D] [Module k D]
    [AddCommGroup B] [Module k B] [Module.Finite k B]
    (M : Presentation k D B)
variable {V W L U X Y : Type*} [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup L] [AddCommGroup U]

/-- The comparison and the trace are kept separate. The first two
orders ensure that the family's Chern class has a common target. -/
theorem curve_lift (p m : ℕ) (hp : 2 ≤ p) (hm : depth p ≤ m)
    (small : Module.finrank k B < M.parameter)
    (C : Passage V W L U)
    (lo : Corner L (2*p) (2*p)) (hi : Corner U (2*p) (2*p+1))
    (source : 0 < M.image → 2*p+2 ≤ m*p → 2*p+1 ≤ m*(p-1) → W)
    (f : V → X) (read : Y → X) (supp : X → Prop)
    (trace : ∀ h a b v, C.compare v = source h a b → supp (f v))
    (compat : ∀ h a b v, C.compare v = source h a b →
      (∀ j, j < p → p+1-j ≤ m*(p-j)) → ∀ t, f v = read t) :
    ∃ h a b, ∃! v, C.compare v = source h a b ∧ supp (f v) ∧ ∀ t, f v = read t := by
  have h := one_parameter M small
  obtain ⟨⟨a,b⟩,j,_⟩ := curve_bounds p m hp hm
  exact ⟨h,a,b,common_entry C lo hi _ f read supp (trace h a b)
    (fun v hv => compat h a b v hv j)⟩

theorem family_bound (i K t c : ℕ)
    (eq : M.image + c = M.parameter) (small : Module.finrank k B ≤ terms i K t) :
    c + (K+i).choose (i+1) ≤ (K+t+i).choose (i+1) := by
  apply binomial_bound
  have h := image_cost M
  omega

end JetCost
