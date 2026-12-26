module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Compact

/-!
# TR-19. Real tensors, extremizers and the squared threshold

The spectral norm and the best ratio are defined on the domains in the original
problem. For positive mode sizes the two extrema are attained, and the ratio can
be tested by polynomial inequalities on the Frobenius unit sphere.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19

variable {d : ℕ} (n : Fin d → ℕ)

/-- One coordinate in each mode. -/
abbrev Index := ∀ i, Fin (n i)

/-- A real tensor of shape `n`. -/
abbrev Tensor := Index n → ℝ

/-- A family of real vectors, one for each mode. -/
abbrev Inputs := ∀ i, Fin (n i) → ℝ

/-- Squared Frobenius norm. -/
def frobSq (T : Tensor n) : ℝ := ∑ a, (T a) ^ 2

/-- Each input has Euclidean norm one. -/
def unitInputs (x : Inputs n) : Prop := ∀ i, ∑ j, (x i j) ^ 2 = 1

/-- Evaluation of the associated multilinear form. -/
def contract (T : Tensor n) (x : Inputs n) : ℝ := ∑ a, T a * ∏ i, x i (a i)

/-- The spectral norm, using the absolute value of the real contraction. -/
def spectral (T : Tensor n) : ℝ :=
  sSup ((fun x => |contract n T x|) '' {x : Inputs n | unitInputs n x})

/-- Best rank-one approximation ratio on nonzero tensors. -/
def tau : ℝ :=
  sInf ((fun T => spectral n T / Real.sqrt (frobSq n T)) '' {T : Tensor n | T ≠ 0})

/-- Polynomial threshold for the squared spectral norm on the Frobenius unit sphere. -/
def Cut (t : ℝ) : Prop :=
  ∃ T : Tensor n, frobSq n T = 1 ∧
    ∀ x : Inputs n, unitInputs n x → contract n T x ^ 2 ≤ t

/-! ## The unit spheres and continuity -/

private theorem compact_sphere (ι : Type) [Fintype ι] :
    IsCompact {v : ι → ℝ | ∑ i, (v i) ^ 2 = 1} := by
  have hbox : IsCompact {v : ι → ℝ | ∀ i, v i ∈ Set.Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite (s := fun _ : ι => Set.Icc (-1 : ℝ) 1) fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_eq (by fun_prop) continuous_const) ?_
  intro v hv i
  have hi : (v i) ^ 2 ≤ ∑ j, (v j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (v j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (hi.trans_eq hv))

theorem compact_unitInputs : IsCompact {x : Inputs n | unitInputs n x} :=
  isCompact_pi_infinite (s := fun i : Fin d => {v : Fin (n i) → ℝ | ∑ j, (v j) ^ 2 = 1})
    fun i => compact_sphere (Fin (n i))

theorem compact_unitTensors : IsCompact {T : Tensor n | frobSq n T = 1} :=
  compact_sphere (Index n)

theorem continuous_spectral : Continuous (spectral n) := by
  refine (compact_unitInputs n).continuous_sSup (f := fun T x => |contract n T x|) ?_
  change Continuous (fun p : Tensor n × Inputs n => |contract n p.1 p.2|)
  unfold contract
  fun_prop

private def basisInputs (a : Index n) : Inputs n :=
  fun i j => if j = a i then 1 else 0

private theorem unit_basisInputs (a : Index n) : unitInputs n (basisInputs n a) := by
  intro i
  simp [basisInputs]

private theorem contract_basisInputs (T : Tensor n) (a : Index n) :
    contract n T (basisInputs n a) = T a := by
  unfold contract
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp [basisInputs]
  · intro b _ hba
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hba
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi))

variable (hn : ∀ i, 0 < n i)

include hn

theorem unitInputs_nonempty : {x : Inputs n | unitInputs n x}.Nonempty :=
  ⟨_, unit_basisInputs n (fun i => ⟨0, hn i⟩)⟩

theorem unitTensors_nonempty : {T : Tensor n | frobSq n T = 1}.Nonempty := by
  let a : Index n := fun i => ⟨0, hn i⟩
  refine ⟨fun b => if b = a then 1 else 0, ?_⟩
  change frobSq n _ = 1
  simp [frobSq]

/-! ## The spectral maximum -/

theorem spectral_isGreatest (T : Tensor n) :
    IsGreatest ((fun x => |contract n T x|) '' {x : Inputs n | unitInputs n x})
      (spectral n T) := by
  have hc : Continuous (fun x => |contract n T x|) := by
    unfold contract
    fun_prop
  obtain ⟨x, hx, hmax, hle⟩ := (compact_unitInputs n).exists_sSup_image_eq_and_ge
    (unitInputs_nonempty n hn) hc.continuousOn
  rw [spectral, hmax]
  refine ⟨⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hle y hy

theorem spectral_attained (T : Tensor n) :
    ∃ x : Inputs n, unitInputs n x ∧ |contract n T x| = spectral n T :=
  (spectral_isGreatest n hn T).1

theorem abs_contract_le_spectral (T : Tensor n) (x : Inputs n) (hx : unitInputs n x) :
    |contract n T x| ≤ spectral n T :=
  (spectral_isGreatest n hn T).2 ⟨x, hx, rfl⟩

theorem spectral_nonneg (T : Tensor n) : 0 ≤ spectral n T := by
  obtain ⟨x, -, hx⟩ := spectral_attained n hn T
  exact (abs_nonneg _).trans_eq hx

theorem spectral_pos (T : Tensor n) (hT : T ≠ 0) : 0 < spectral n T := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hT
  have h := abs_contract_le_spectral n hn T _ (unit_basisInputs n a)
  rw [contract_basisInputs] at h
  exact (abs_pos.mpr ha).trans_le h

omit hn in
/-- The tensor product of the unit inputs has squared norm one. -/
theorem unit_rankOne (x : Inputs n) (hx : unitInputs n x) :
    frobSq n (fun a => ∏ i, x i (a i)) = 1 := by
  unfold frobSq
  simp_rw [← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun i j => (x i j) ^ 2)]
  exact Finset.prod_eq_one fun i _ => hx i

omit hn in
theorem contract_sq_le_frobSq (T : Tensor n) (x : Inputs n) (hx : unitInputs n x) :
    contract n T x ^ 2 ≤ frobSq n T := by
  calc
    contract n T x ^ 2 ≤ frobSq n T * frobSq n (fun a => ∏ i, x i (a i)) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ T (fun a => ∏ i, x i (a i))
    _ = frobSq n T := by rw [unit_rankOne n x hx, mul_one]

theorem spectral_le_frob (T : Tensor n) : spectral n T ≤ Real.sqrt (frobSq n T) := by
  obtain ⟨x, hx, hmax⟩ := spectral_attained n hn T
  apply Real.le_sqrt_of_sq_le
  rw [← hmax, sq_abs]
  exact contract_sq_le_frobSq n T x hx

/-! ## Normalization and the minimum over nonzero tensors -/

omit hn in
theorem frobSq_pos (T : Tensor n) (hT : T ≠ 0) : 0 < frobSq n T := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hT
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ _, sq_pos_of_ne_zero ha⟩

omit hn in
theorem ne_zero_of_unit (T : Tensor n) (hT : frobSq n T = 1) : T ≠ 0 := by
  rintro rfl
  simp [frobSq] at hT

theorem spectral_div (T : Tensor n) (c : ℝ) :
    spectral n (fun a => T a / c) = spectral n T / |c| := by
  have hdiv (x : Inputs n) :
      |contract n (fun a => T a / c) x| = |contract n T x| / |c| := by
    unfold contract
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, abs_div]
  apply le_antisymm
  · obtain ⟨x, hx, hmax⟩ := spectral_attained n hn (fun a => T a / c)
    rw [← hmax, hdiv]
    exact div_le_div_of_nonneg_right (abs_contract_le_spectral n hn T x hx) (abs_nonneg _)
  · obtain ⟨x, hx, hmax⟩ := spectral_attained n hn T
    rw [← hmax, ← hdiv]
    exact abs_contract_le_spectral n hn _ x hx

theorem normalize (T : Tensor n) (hT : T ≠ 0) :
    ∃ S : Tensor n, frobSq n S = 1 ∧ spectral n S = spectral n T / Real.sqrt (frobSq n T) := by
  have hpos := frobSq_pos n T hT
  refine ⟨fun a => T a / Real.sqrt (frobSq n T), ?_, ?_⟩
  · change ∑ a, (T a / Real.sqrt (frobSq n T)) ^ 2 = 1
    simp_rw [div_pow, ← Finset.sum_div, Real.sq_sqrt hpos.le]
    exact div_self hpos.ne'
  · rw [spectral_div n hn, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The infimum defining the ratio is a minimum, even though its domain is noncompact. -/
theorem tau_isLeast :
    IsLeast ((fun T => spectral n T / Real.sqrt (frobSq n T)) '' {T : Tensor n | T ≠ 0})
      (tau n) := by
  obtain ⟨S, hS, hmin⟩ := (compact_unitTensors n).exists_isMinOn
    (unitTensors_nonempty n hn) (continuous_spectral n).continuousOn
  change frobSq n S = 1 at hS
  have hleast : IsLeast
      ((fun T => spectral n T / Real.sqrt (frobSq n T)) '' {T : Tensor n | T ≠ 0})
      (spectral n S) := by
    refine ⟨⟨S, ne_zero_of_unit n S hS, by simp [hS]⟩, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨U, hU, heq⟩ := normalize n hn T hT
    exact (hmin hU).trans_eq heq
  rw [tau, hleast.csInf_eq]
  exact hleast

theorem tau_attained : ∃ T : Tensor n, frobSq n T = 1 ∧ spectral n T = tau n := by
  obtain ⟨T, hT, heq⟩ := (tau_isLeast n hn).1
  obtain ⟨S, hS, hnorm⟩ := normalize n hn T hT
  exact ⟨S, hS, hnorm.trans heq⟩

theorem tau_pos : 0 < tau n := by
  obtain ⟨T, hT, heq⟩ := tau_attained n hn
  exact (spectral_pos n hn T (ne_zero_of_unit n T hT)).trans_eq heq

theorem tau_le_one : tau n ≤ 1 := by
  obtain ⟨T, hT, heq⟩ := tau_attained n hn
  rw [← heq]
  simpa [hT] using spectral_le_frob n hn T

/-- The sharp constant in the norm inequality, including the zero tensor. -/
theorem tau_isGreatest :
    IsGreatest {c : ℝ | ∀ T : Tensor n, c * Real.sqrt (frobSq n T) ≤ spectral n T}
      (tau n) := by
  constructor
  · intro T
    by_cases hT : T = 0
    · subst T
      simpa [frobSq] using spectral_nonneg n hn 0
    · apply (le_div_iff₀ (Real.sqrt_pos.mpr (frobSq_pos n T hT))).mp
      exact (tau_isLeast n hn).2 ⟨T, hT, rfl⟩
  · intro c hc
    obtain ⟨T, hT, heq⟩ := tau_attained n hn
    simpa [hT, heq] using hc T

/-- The threshold includes the endpoint because both extrema are attained. -/
theorem cut_iff (t : ℝ) : Cut n t ↔ tau n ^ 2 ≤ t := by
  constructor
  · rintro ⟨T, hT, hall⟩
    obtain ⟨x, hx, hmax⟩ := spectral_attained n hn T
    have hle : tau n ≤ spectral n T := by
      simpa [hT] using (tau_isGreatest n hn).1 T
    calc
      tau n ^ 2 ≤ spectral n T ^ 2 :=
        (sq_le_sq₀ (tau_pos n hn).le (spectral_nonneg n hn T)).mpr hle
      _ = contract n T x ^ 2 := by rw [← hmax, sq_abs]
      _ ≤ t := hall x hx
  · intro ht
    obtain ⟨T, hT, heq⟩ := tau_attained n hn
    refine ⟨T, hT, fun x hx => ?_⟩
    apply le_trans _ ht
    rw [← heq, sq_le_sq, abs_of_nonneg (spectral_nonneg n hn T)]
    exact abs_contract_le_spectral n hn T x hx

end TensorFrontiers.TR19
