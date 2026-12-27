module

public import FixedXC.SupportFrame
public import PolygonXC.Stability

/-! Every dictionary that serves a class of columns defines the coordinates
of their samples over a common small field. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FixedXC.SupportFrame

open PolygonXC.Dictionary

variable {d n r : ℕ} (q : SupportFrame d n) (D : Dict (n * (d+1)) r)

private abbrev Coord (d r : ℕ) := Fin d ⊕ Option (Fin r)

private def coord : (Coord d r → ℝ) →ₗ[ℝ] Point d where
  toFun z := WithLp.toLp 2 (fun i ↦ z (.inl i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def incidence : Submodule ℝ (Coord d r → ℝ) where
  carrier := {z | ∀ u : Fin n × Fin (d+1),
    q.f u.1 u.2 (coord z) - z (.inr none) * q.f u.1 u.2 (q.p u.1) =
    q.scale * ∑ k, (D (finProdFinEquiv u) k).val * z (.inr (some k))}
  zero_mem' := by simp
  add_mem' := by
    intro z w hz hw u
    simp only [map_add, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    linarith only [hz u, hw u]
  smul_mem' := by
    intro a z hz u
    have hsum :
        (∑ k, (D (finProdFinEquiv u) k).val * (a • z) (.inr (some k))) =
          a * ∑ k, (D (finProdFinEquiv u) k).val * z (.inr (some k)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ mul_left_comm _ _ _)
    rw [hsum]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    linarith only [congrArg (fun x : ℝ ↦ a * x) (hz u)]

private def lift (i : Fin n) (a : Coef r) : Coord d r → ℝ :=
  Sum.elim (fun k ↦ q.p i k) (fun o ↦ o.elim 1 (fun k ↦ (a k).val))

private theorem lift_mem (i : Fin n) (a : Coef r)
    (ha : readout D a = columns q.matrix i) : q.lift i a ∈ q.incidence D := by
  intro u
  have h : readout D a (finProdFinEquiv u) = q.matrix (finProdFinEquiv u) i :=
    congrFun ha (finProdFinEquiv u)
  rw [matrix_at, eq_div_iff q.scale_pos.ne'] at h
  change q.f u.1 u.2 (q.p i) - 1 * q.f u.1 u.2 (q.p u.1) =
    q.scale * readout D a (finProdFinEquiv u)
  rw [one_mul, mul_comm q.scale, h]
  rfl

private theorem zero_readout (a : Coef r) (i : Fin (n * (d+1))) (hi : readout D a i = 0)
    {T : ℝ → ℝ} (hT : T 0 = 0) :
    ∑ k, (D i k).val * T (a k).val = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ mul_nonneg (D i k).property.1 (a k).property.1)).mp hi
  refine Finset.sum_eq_zero (fun k hk ↦ ?_)
  rcases mul_eq_zero.mp (hz k hk) with h | h
  · rw [h, zero_mul]
  · rw [h, hT, mul_zero]

/-- The number of field generators depends on dimension and width, with
no dependence on the size of the dictionary's assigned class. -/
theorem dictionary_field :
    ∃ (l : ℕ) (g : Fin l → ℝ), 4 * l ≤ (r + d + 1) ^ 2 ∧
      ∀ (i : Fin n) (a : Coef r), readout D a = columns q.matrix i →
        ∀ j, q.p i j ∈ IntermediateField.adjoin ℚ (Set.range g) := by
  obtain ⟨l, g, T, hl, h₀, h₁, hmem, hS⟩ :=
    PolygonXC.Lower.subspace_retraction (q.incidence D)
  have hc : Fintype.card (Coord d r) = r+d+1 := by
    simp only [Coord, Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    omega
  rw [hc] at hl
  refine ⟨l, g, hl, fun i a ha ↦ ?_⟩
  let z := fun b ↦ T (q.lift i a b)
  have he : coord z = q.p i := by
    apply q.unique i
    intro t
    have hzero : readout D a (finProdFinEquiv (i,t)) = 0 := by
      rw [ha]
      change q.matrix (finProdFinEquiv (i,t)) i = 0
      rw [matrix_at]
      simp [slack]
    have h := hS _ (q.lift_mem D i a ha) (i,t)
    change q.f i t (coord z) - T 1 * q.f i t (q.p i) =
      q.scale * ∑ k, (D (finProdFinEquiv (i,t)) k).val * T (a k).val at h
    rw [h₁, one_mul, zero_readout D a _ hzero h₀, mul_zero] at h
    exact sub_eq_zero.mp h
  intro j
  rw [← he]
  exact hmem (q.p i j)

theorem class_bound (F : Finset (Fin n))
    (ha : ∀ i ∈ F, ∃ a : Coef r, readout D a = columns q.matrix i) :
    4 * (d * F.card) ≤ (r + d + 1) ^ 2 := by
  obtain ⟨l, g, hl, hmem⟩ := q.dictionary_field D
  let K := IntermediateField.adjoin ℚ (Set.range g)
  let f : ↥F × Fin d → Fin n × Fin d := fun v ↦ (v.1.val, v.2)
  have hinj : Function.Injective f := fun _ _ h ↦
    Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
  let e := (Fintype.equivFin (↥F × Fin d)).symm
  have hi := q.independent.comp (f ∘ e) (hinj.comp e.injective)
  have hcount : Fintype.card (↥F × Fin d) ≤ Fintype.card (Fin l) := by
    apply PolygonXC.Lower.card_le_generators hi g
    intro i
    obtain ⟨a, h⟩ := ha _ (e i).1.property
    exact isAlgebraic_algebraMap (A := ℝ) (⟨_, hmem _ a h (e i).2⟩ : K)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin,
    Nat.mul_comm F.card d] at hcount
  exact (Nat.mul_le_mul_left 4 hcount).trans hl

theorem menu_lower [NeZero n] {j : ℕ} (hj : 1 ≤ j) (h : menuValue q.matrix r j = 0) :
    4 * (d * n) ≤ j * (r + d + 1) ^ 2 := by
  obtain ⟨D, σ, a, ha⟩ := outputs_mem.mp ((menuValue_zero_iff _ _ hj).mp h)
  have hclass (z : Fin j) :
      4 * (d * (Finset.univ.filter (fun i ↦ σ i = z)).card) ≤ (r + d + 1) ^ 2 :=
    q.class_bound (D z) _ (fun i hi ↦ ⟨a i, by
      rw [← (Finset.mem_filter.mp hi).2]
      exact ha i⟩)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun z _ ↦ hclass z)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_card_fiberwise_eq_card_filter] at hsum
  simpa using hsum

end FixedXC.SupportFrame
