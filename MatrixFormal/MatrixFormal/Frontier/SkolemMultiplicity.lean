import MatrixFormal.Frontier.SkolemJets
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Effective finite-jet cut-off via Cayley–Hamilton. -/
open scoped Matrix
open Matrix NormedSpace Polynomial

namespace SkolemMultiplicity
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type) := Matrix ι ι ℝ

def readout (u v : ι → ℝ) : Mat ι →ₗ[ℝ] ℝ where
  toFun x := u ⬝ᵥ (x *ᵥ v)
  map_add' x y := by simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' c x := by simp [Matrix.smul_mulVec, dotProduct_smul]

theorem readout_exp (a : Mat ι) (u v : ι → ℝ) (t : ℝ) :
    readout u v (exp ℝ (t • a)) = SkolemTangencies.observation a u v t := by
  simp only [readout, SkolemTangencies.observation, LinearMap.coe_mk, AddHom.coe_mk,
    dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

def jet (a : Mat ι) (u v : ι → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  readout (u ᵥ* (a^k)) v (exp ℝ (t • a))

theorem jet_zero (a : Mat ι) (u v : ι → ℝ) (t : ℝ) :
    jet a u v 0 t = SkolemTangencies.observation a u v t := by
  simp [jet, readout_exp]

omit [DecidableEq ι] in
private theorem readout_move (u v : ι → ℝ) (w x : Mat ι) :
    readout u v (w * x) = readout (u ᵥ* w) v x := by
  change u ⬝ᵥ ((w * x) *ᵥ v) = (u ᵥ* w) ⬝ᵥ (x *ᵥ v)
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]

theorem jet_derivative (a : Mat ι) (u v : ι → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (jet a u v k) (jet a u v (k+1) t) t := by
  open scoped Matrix.Norms.Operator in
  let l := LinearMap.toContinuousLinearMap (readout (u ᵥ* a^k) v)
  open scoped Matrix.Norms.Operator in
  have he := l.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (𝕂 := ℝ) a t)
  convert he using 1
  change readout (u ᵥ* a^(k+1)) v (exp ℝ (t • a)) =
    readout (u ᵥ* a^k) v (a * exp ℝ (t • a))
  rw [readout_move, pow_succ, Matrix.vecMul_vecMul]

private theorem annihilates_powers [Nonempty ι] (a : Mat ι) (l : Mat ι →ₗ[ℝ] ℝ)
    (h : ∀ k < Fintype.card ι, l (a^k) = 0) (n : ℕ) : l (a^n) = 0 := by
  have hq : a.charpoly ≠ 1 := by
    intro e
    have z := congrArg Polynomial.natDegree e
    simp [Fintype.card_ne_zero] at z
  let p : ℝ[X] := X^n %ₘ a.charpoly
  have deg : p.natDegree < Fintype.card ι := by
    simpa [p] using natDegree_modByMonic_lt (X^n) a.charpoly_monic hq
  have eq : aeval a p = a^n := by
    simp [p, aeval_modByMonic_eq_self_of_root a.charpoly_monic a.aeval_self_charpoly]
  rw [← eq, aeval_eq_sum_range' deg, map_sum]
  apply Finset.sum_eq_zero
  intro k hk
  rw [map_smul, h k (Finset.mem_range.mp hk), smul_zero]

private theorem annihilates_exp [Nonempty ι] (a : Mat ι) (l : Mat ι →ₗ[ℝ] ℝ)
    (h : ∀ k < Fintype.card ι, l (a^k) = 0) (z : ℝ) : l (exp ℝ (z • a)) = 0 := by
  open scoped Matrix.Norms.Operator in
  have he := (exp_series_hasSum_exp' (𝕂 := ℝ) (z • a)).mapL (LinearMap.toContinuousLinearMap l)
  have zall := annihilates_powers a l h
  simpa [smul_pow, zall] using he.tsum_eq.symm

theorem flat_implies_zero [Nonempty ι] (a : Mat ι) (u v : ι → ℝ) (t : ℝ)
    (h : ∀ k < Fintype.card ι, jet a u v k t = 0) (s : ℝ) :
    SkolemTangencies.observation a u v s = 0 := by
  let w := exp ℝ (t • a) *ᵥ v
  have hl (k : ℕ) (hk : k < Fintype.card ι) : readout u w (a^k) = 0 := by
    change u ⬝ᵥ (a^k *ᵥ (exp ℝ (t • a) *ᵥ v)) = 0
    rw [Matrix.dotProduct_mulVec]; exact h k hk
  have result := annihilates_exp a (readout u w) hl (s-t)
  have comm : Commute ((s-t) • a) (t • a) := ((Commute.refl a).smul_left _).smul_right _
  have he : exp ℝ ((s-t) • a) * exp ℝ (t • a) = exp ℝ (s • a) := by
    rw [← Matrix.exp_add_of_commute _ _ _ comm, ← add_smul, sub_add_cancel]
  rw [← readout_exp, ← he]
  change u ⬝ᵥ ((exp ℝ ((s-t) • a) * exp ℝ (t • a)) *ᵥ v) = 0
  rw [← Matrix.mulVec_mulVec]
  exact result

theorem identically_zero_iff [Nonempty ι] (a : Mat ι) (u v : ι → ℝ) :
    (∀ t, SkolemTangencies.observation a u v t = 0) ↔
    ∀ k < Fintype.card ι, readout u v (a^k) = 0 := by
  constructor
  · intro hz
    have allj (k : ℕ) : ∀ t, jet a u v k t = 0 := by
      induction k with
      | zero => exact fun t => (jet_zero a u v t).trans (hz t)
      | succ k ih =>
        have fzero : jet a u v k = fun _ => 0 := funext ih
        intro t
        simpa [fzero] using (jet_derivative a u v k t).deriv.symm
    intro k _
    have h := allj k 0
    simpa [jet, readout, Matrix.dotProduct_mulVec] using h
  · intro h
    exact fun t => (readout_exp a u v t).symm.trans (annihilates_exp a _ h t)

theorem nonzero_gives_jet [Nonempty ι] (a : Mat ι) (u v : ι → ℝ)
    (hn : ∃ k < Fintype.card ι, readout u v (a^k) ≠ 0) (t : ℝ) :
    ∃ k < Fintype.card ι, jet a u v k t ≠ 0 := by
  by_contra! h
  obtain ⟨k, hk, nk⟩ := hn
  exact nk ((identically_zero_iff a u v).1 (flat_implies_zero a u v t h) k hk)

theorem reduced_bounded_skolem [Nonempty ι] (a : Mat ι) (u v : ι → ℝ)
    (hn : ∃ k < Fintype.card ι, readout u v (a^k) ≠ 0) (lo hi : ℝ) :
    (∃ t ∈ Set.Icc lo hi, SkolemTangencies.observation a u v t = 0) ↔
      ∃ r, 0 < r ∧ r < Fintype.card ι ∧ ∃ t ∈ Set.Icc lo hi,
        SkolemJets.energy (jet a u v) r t = 0 ∧ SkolemJets.slope (jet a u v) r t = 0 ∧
          0 < SkolemJets.curvature (jet a u v) r t := by
  simpa only [jet_zero] using SkolemJets.bounded_iff_some_nondegenerate_energy
    (j := jet a u v) lo hi (Fintype.card ι) (fun t _ => nonzero_gives_jet a u v hn t)

def energyWeight {R : Type} [CommSemiring R] (a : Matrix ι ι R) (u : ι → R) (r : Nat) :
    ι × ι → R := fun p => ∑ k ∈ Finset.range r,
      SkolemTangencies.vecPair (u ᵥ* a^k) (u ᵥ* a^k) p

def query (a : Mat ι) (u v : ι → ℝ) (r : ℕ) : ℝ → ℝ :=
  SkolemTangencies.observation (SkolemTangencies.generator a a) (energyWeight a u r)
    (SkolemTangencies.vecPair v v)

theorem query_eq (a : Mat ι) (u v : ι → ℝ) (r : Nat) :
    query a u v r = SkolemJets.energy (jet a u v) r := by
  funext t
  have h : jet a u v = fun k => SkolemTangencies.observation a (u ᵥ* a^k) v := by
    funext k s
    exact readout_exp a (u ᵥ* a^k) v s
  rw [h]
  exact SkolemJets.energy_realization a (fun k => u ᵥ* a^k) v r t

theorem query_nonnegative (a : Mat ι) (u v : ι → ℝ) (r : Nat) (t : ℝ) :
    0 ≤ query a u v r t := by rw [query_eq]; exact SkolemJets.energy_nonneg _ _ _

/-- Exact all-input finite disjunction, allowing other degenerate zeros in
each query. A root with positive second derivative refers to the analytic
extension of the output to the full real line, even when it is an endpoint. -/
theorem bounded_skolem_nondegenerate_queries [Nonempty ι]
    (a : Mat ι) (u v : ι → ℝ) (lo hi : ℝ) :
    (∃ t ∈ Set.Icc lo hi, SkolemTangencies.observation a u v t = 0) ↔
      (lo ≤ hi ∧ ∀ k < Fintype.card ι, readout u v (a^k) = 0) ∨
      ∃ r, 0 < r ∧ r < Fintype.card ι ∧ ∃ t ∈ Set.Icc lo hi,
        query a u v r t = 0 ∧ deriv (query a u v r) t = 0 ∧
        0 < deriv (deriv (query a u v r)) t := by
  have d1 (r : ℕ) : deriv (query a u v r) = SkolemJets.slope (jet a u v) r := by
    funext t
    rw [query_eq]
    exact (SkolemJets.hasDeriv_energy (jet_derivative a u v) r t).deriv
  have d2 (r : ℕ) (t : ℝ) : deriv (deriv (query a u v r)) t =
      SkolemJets.curvature (jet a u v) r t := by
    rw [d1]
    exact (SkolemJets.hasDeriv_slope (jet_derivative a u v) r t).deriv
  constructor
  · intro root
    by_cases h : ∀ k < Fintype.card ι, readout u v (a^k) = 0
    · obtain ⟨t, h₀, _⟩ := root
      exact Or.inl ⟨h₀.1.trans h₀.2, h⟩
    · push_neg at h
      obtain ⟨r, hr, rd, t, ht, e, s, c⟩ := (reduced_bounded_skolem a u v h lo hi).1 root
      exact Or.inr ⟨r, hr, rd, t, ht, by rwa [query_eq], by rwa [d1], by rwa [d2]⟩
  · rintro (⟨hi', h⟩ | ⟨r, hr, _, t, ht, e, _, _⟩)
    · exact ⟨lo, ⟨le_refl _, hi'⟩, (identically_zero_iff a u v).2 h _⟩
    · rw [query_eq] at e
      have h : jet a u v 0 t ^ 2 ≤ SkolemJets.energy (jet a u v) r t :=
        Finset.single_le_sum (fun i _ => sq_nonneg (jet a u v i t)) (Finset.mem_range.mpr hr)
      rw [e, jet_zero] at h
      exact ⟨t, ht, sq_eq_zero_iff.mp <| le_antisymm h (sq_nonneg _)⟩

#print axioms reduced_bounded_skolem
#print axioms bounded_skolem_nondegenerate_queries
end
end SkolemMultiplicity
