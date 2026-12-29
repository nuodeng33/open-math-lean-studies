import FiberPick

noncomputable section
namespace TraceLimit

variable {F : Type*} [Field F] [CharZero F]

variable {I : Type*} [Fintype I] [DecidableEq I]
  {P : Type*} [Ring P] [Algebra F P]

theorem negativePartner {a : F} {x : P} (ha : a ≠ 0) (hx : x ≠ 0) :
    a • x ≠ -(a • x) := by
  intro h
  have hz : (2:F) • (a • x) = 0 := by
    rw [two_smul,← eq_neg_iff_add_eq_zero]
    exact h
  exact smul_ne_zero (by norm_num : (2:F) ≠ 0) (smul_ne_zero ha hx) hz

variable {Y : Type*} [AddCommGroup Y] [Module F Y]

omit [CharZero F] [Algebra F P] in
theorem exchange (q : (I → F) →ₗ[F] Y) (B C : I → P)
    (sep : ∀ i j, j ≠ i → ∃ σ : I → F, σ i ≠ σ j ∧
      ∀ x ∈ LinearMap.ker q, σ*x ∈ LinearMap.ker q)
    (partner : ∀ i, ∃ j, C i * B j ≠ C j * B i ∧
      (Pi.single i (1:F) ∈ LinearMap.ker q → Pi.single j (1:F) ∈ LinearMap.ker q))
    (same : ∀ i j, Pi.single i (1:F) ∈ LinearMap.ker q →
      Pi.single j (1:F) ∈ LinearMap.ker q → C i*B j = C j*B i) :
    Function.Injective q := by
  rw [← LinearMap.ker_eq_bot,eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  funext i
  by_contra hi
  have h := getLine (LinearMap.ker q) i (sep i) x hx hi
  obtain ⟨j,hne,hker⟩ := partner i
  exact hne (same i j h (hker h))

end TraceLimit
