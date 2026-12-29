import FiberExchange

noncomputable section
namespace TraceLimit

variable {F : Type*} [Field F] [CharZero F]

variable {I : Type*} [Fintype I] [DecidableEq I]
  {P : Type*} [Ring P] [Algebra F P]

variable {Y E U V : Type*} [AddCommGroup Y] [Module F Y] [AddCommGroup E] [Module F E]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

theorem allProbes (q : (I → F) →ₗ[F] Y) (B C : I → P)
    {x y z : F} (h4 : swapCondition 4 x y z) (h8 : swapCondition 8 x y z)
    (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (sep : ∀ i j, j ≠ i → ∃ σ : I → F, σ i ≠ σ j ∧
      ∀ v ∈ LinearMap.ker q, σ*v ∈ LinearMap.ker q)
    (adjacent : ∀ i, ∃ j w c, (c = x ∨ c = y ∨ c = z) ∧ w ≠ (0:P) ∧
       C i * B j = c • w ∧ C j * B i = -(c • w) ∧
      (Pi.single i (1:F) ∈ LinearMap.ker q → Pi.single j (1:F) ∈ LinearMap.ker q))
    (same : ∀ i j, Pi.single i (1:F) ∈ LinearMap.ker q →
      Pi.single j (1:F) ∈ LinearMap.ker q → C i*B j = C j*B i) :
    Function.Injective q := by
  refine exchange q B C sep ?_ same
  intro i
  obtain ⟨j,w,c,hc,hw,h1,h2,hj⟩ := adjacent i
  refine ⟨j,?_,hj⟩
  rw [h1,h2]
  have he := each h4 h8 hne
  have hn : c ≠ 0 := by rcases hc with rfl|rfl|rfl <;> tauto
  exact negativePartner hn hw

open Module

omit [CharZero F] [Fintype I] [DecidableEq I] in
theorem disjoint [FiniteDimensional F E] [FiniteDimensional F U] [FiniteDimensional F V]
    (q : (I → F) →ₗ[F] Y) (hQ : Function.Injective q)
    (k : V →ₗ[F] I → F) (hk : Function.Injective k)
    (a : U →ₗ[F] E) (ha : Function.Injective a)
    (R : V →ₗ[F] E) (observe : E →ₗ[F] Y)
    (sa : ∀ u, observe (a u) = 0) (sb : ∀ v, observe (R v) = q (k v)) :
    finrank F U + finrank F V ≤ finrank F E := by
  rw [← Module.finrank_prod]
  refine LinearMap.finrank_le_finrank_of_injective (f := a.coprod R) ?_
  rintro ⟨u,v⟩ ⟨w,z⟩ he
  change a u + R v = a w + R z at he
  have h := congrArg observe he
  rw [map_add,map_add,sa,sa,zero_add,zero_add,sb,sb] at h
  obtain rfl := hk (hQ h)
  exact Prod.ext (ha (add_right_cancel he)) rfl

theorem totalDimension [FiniteDimensional F E] [FiniteDimensional F U] [FiniteDimensional F V] (q : (I → F) →ₗ[F] Y) (B C : I → P)
    {x y z : F} (h4 : swapCondition 4 x y z) (h8 : swapCondition 8 x y z)
    (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (sep : ∀ i j, j ≠ i → ∃ σ : I → F, σ i ≠ σ j ∧
      ∀ v ∈ LinearMap.ker q, σ*v ∈ LinearMap.ker q)
    (adjacent : ∀ i, ∃ j w c, (c = x ∨ c = y ∨ c = z) ∧ w ≠ (0:P) ∧
       C i * B j = c • w ∧ C j * B i = -(c • w) ∧
      (Pi.single i (1:F) ∈ LinearMap.ker q → Pi.single j (1:F) ∈ LinearMap.ker q))
    (same : ∀ i j, Pi.single i (1:F) ∈ LinearMap.ker q →
      Pi.single j (1:F) ∈ LinearMap.ker q → C i*B j = C j*B i)
    (k : V →ₗ[F] I → F) (hk : Function.Injective k)
    (a : U →ₗ[F] E) (ha : Function.Injective a)
    (R : V →ₗ[F] E) (observe : E →ₗ[F] Y)
    (sa : ∀ u, observe (a u) = 0) (sb : ∀ v, observe (R v) = q (k v))
    (nu : finrank F U = 512 * 512) (nv : finrank F V = Nat.choose 512 2) :
    392960 ≤ finrank F E := by
  have hi := allProbes q B C h4 h8 hne sep adjacent same
  have hv := disjoint q hi k hk a ha R observe sa sb
  rw [nu,nv,show Nat.choose 512 2 = 130816 by rw [Nat.choose_two_right]] at hv
  exact hv

end TraceLimit
