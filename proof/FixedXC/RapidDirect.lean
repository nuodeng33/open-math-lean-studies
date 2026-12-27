module

public import FixedXC.RapidDirectStride
public import FixedXC.GeometricLift
public import FixedXC.Lift

/-! Direct bounds for a rapid signed factor, and for the moment curve in
arbitrary dimension sampled at positive parameters with a fixed ratio gap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Direct

open PolygonXC

variable {d n r : ℕ} {K Q : ℝ} {J : Type}

/-- Explicit dictionary width in the strong separation regime. -/
theorem rapid_bound (hr : 0 < r) (hK : 1 < K) (hs : 4*r ≤ K*K) (hd : 2*(r:ℝ)*r ≤ K)
    {A : Fin n → Row r} (h : Rapid (K*K) A)
    (M : Fin n → J → ℝ) (hn : ∀ i j, 0 ≤ M i j)
    (he : ∀ j, ∃ c : Row r, ∀ i, M i j = eval (A i) c) (hn' : 2 ≤ n) :
    ∃ m : ℕ, (m : ℝ) ≤ constant r * (Real.sqrt n * Real.log n) ∧ Width M m :=
  ⟨_, cost_bound r hn', width h hr hK hs hd M hn he⟩

/-- A fixed gap strictly above one suffices, uniformly over the row count
and even over infinite families of nonnegative tests. -/
theorem fixed_gap (r : ℕ) (hr : 0 < r) (hQ : 1 < Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ (J : Type) (A : Fin n → Row r),
      Rapid Q A → ∀ M : Fin n → J → ℝ, (∀ i j, 0 ≤ M i j) →
      (∀ j, ∃ c : Row r, ∀ i, M i j = eval (A i) c) →
      ∃ m : ℕ, (m : ℝ) ≤ C * (Real.sqrt n * Real.log n) ∧ Width M m := by
  obtain ⟨s, hs, hg⟩ := stride_exists r hQ
  have hp : 0 < constant r := by
    have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold constant coefficient
    positivity
  refine ⟨(s : ℝ)*constant r, by positivity, fun n hn _ A h M hnn he ↦
    ⟨s*cost r n, ?_, width_stride h hr hQ hs hg M hnn he⟩⟩
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (cost_bound r hn) (Nat.cast_nonneg _)

/-- The first coordinate of the augmented moment row is its homogenizing unit. -/
def moment (d : ℕ) (t : ℝ) : Point d := WithLp.toLp 2 (fun j ↦ t^(j.val+1))

def powers (d : ℕ) (t : Fin n → ℝ) (i : Fin n) (j : Fin (d+1)) := t i ^ j.val

theorem powers_rapid (hQ : 1 < Q) (d : ℕ) {t : Fin n → ℝ} (ht : ∀ i, 0 < t i)
    (hgap : ∀ i j, i < j → Q * t i ≤ t j) : Rapid Q (powers d t) := by
  refine ⟨fun i j ↦ pow_pos (ht i) _, fun i j hij a b hab ↦ ?_⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hab)
  have hle : t i ≤ t j := (le_mul_of_one_le_left (ht i).le hQ.le).trans (hgap i j hij)
  have h := mul_le_mul (hgap i j hij) (pow_le_pow_left₀ (ht i).le hle k)
    (pow_nonneg (ht i).le k) (ht j).le
  unfold powers
  rw [hk]
  calc
    _ = (t i ^ a.val * t j ^ a.val) * (Q * t i * t i ^ k) := by
      rw [pow_succ, pow_add]
      ring
    _ ≤ (t i ^ a.val * t j ^ a.val) * (t j * t j ^ k) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg (pow_nonneg (ht i).le _) (pow_nonneg (ht j).le _))
    _ = _ := by rw [pow_succ, pow_add]; ring

theorem moment_tests (d : ℕ) (t : Fin n → ℝ) (j : Test (moment d ∘ t)) :
    ∃ c : Row (d+1), ∀ i, testColumn (moment d ∘ t) i j = eval (powers d t i) c := by
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  refine ⟨Fin.cons j.val.2 (fun k ↦ j.val.1 (B k)), fun i ↦ ?_⟩
  have he : j.val.1 (moment d (t i)) = ∑ k, t i ^ (k.val+1) * j.val.1 (B k) := by
    have h := congrArg j.val.1 (B.sum_repr (moment d (t i))).symm
    simpa only [map_sum, map_smul, smul_eq_mul, B, EuclideanSpace.basisFun_repr,
      moment, PiLp.toLp_apply] using h
  rw [eval, Fin.sum_univ_succ]
  simp only [testColumn, Function.comp_apply, he, powers, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, Fin.val_succ, pow_zero, one_mul, add_comm]

/-- Positive moment samples spaced by at least `K²`. The exact bounded
formulation has the explicit integer size `cost (d+1) n`. -/
theorem moment_formulation (d : ℕ) (hn : 0 < n) (hK : 1 < K)
    (hs : 4*((d+1 : ℕ) : ℝ) ≤ K*K) (hd : 2*((d+1 : ℕ) : ℝ)*((d+1 : ℕ) : ℝ) ≤ K)
    {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) (hgap : ∀ i j, i < j → K*K * t i ≤ t j) :
    HasExtendedFormulation (convexHull ℝ (Set.range (moment d ∘ t))) (cost (d+1) n) := by
  apply formulation_of_test_width hn
  have h := powers_rapid (one_lt_mul_of_lt_of_le hK hK.le) d ht hgap
  exact width h (Nat.succ_pos _) hK hs hd _
    (fun i j ↦ j.property i) (moment_tests d t)

/-- A uniform extension bound for every fixed consecutive ratio gap. -/
theorem moment_fixed_gap (d : ℕ) (hQ : 1 < Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : Fin n → ℝ, (∀ i, 0 < t i) →
      (∀ i j, i < j → Q * t i ≤ t j) →
      ∃ m : ℕ, (m : ℝ) ≤ C * (Real.sqrt n * Real.log n) ∧
        HasExtendedFormulation (convexHull ℝ (Set.range (moment d ∘ t))) m := by
  obtain ⟨C, hp, hw⟩ := fixed_gap (d+1) (Nat.succ_pos _) hQ
  refine ⟨C, hp, fun n hn t ht hg ↦ ?_⟩
  obtain ⟨m, hm, hf⟩ := hw n hn _ _ (powers_rapid hQ d ht hg)
    (testColumn (moment d ∘ t)) (fun i j ↦ j.property i) (moment_tests d t)
  exact ⟨m, hm, formulation_of_test_width (by omega) _ hf⟩

theorem moment_geometric (d : ℕ) (hQ : 1 < Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : Fin n → ℝ, (∀ i, 0 < t i) →
      (∀ i j, i < j → Q * t i ≤ t j) →
      ∃ m : ℕ, (m : ℝ) ≤ C * (Real.sqrt n * Real.log n) ∧
        HasGeometricExtension (convexHull ℝ (Set.range (moment d ∘ t))) m := by
  obtain ⟨C, hp, hw⟩ := moment_fixed_gap d hQ
  refine ⟨C, hp, fun n hn t ht hg ↦ ?_⟩
  obtain ⟨m, hm, hf⟩ := hw n hn t ht hg
  exact ⟨m, hm, hf.geometric⟩

/-- Only consecutive parameters need to be checked. -/
theorem all_gaps {t : Fin n → ℝ} (hQ : 1 < Q) (ht : ∀ i, 0 < t i)
    (hg : ∀ i j, i.val + 1 = j.val → Q * t i ≤ t j) :
    ∀ i j, i < j → Q * t i ≤ t j := by
  have hm : Monotone t := by
    cases n with
    | zero => exact fun i ↦ Fin.elim0 i
    | succ n =>
      refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
      exact (le_mul_of_one_le_left (ht _).le hQ.le).trans (hg i.castSucc i.succ rfl)
  intro i j hij
  let k : Fin n := ⟨i.val+1, by omega⟩
  exact (hg i k rfl).trans (hm (show k ≤ j from hij))

/-- In particular the explicit numerical estimate is available with no
unspecified separation parameters. -/
theorem moment_bound (d : ℕ) (hn : 2 ≤ n) {t : Fin n → ℝ} (ht : ∀ i, 0 < t i)
    (hg : ∀ i j, i.val + 1 = j.val →
      (jump (d+1) : ℝ) * jump (d+1) * t i ≤ t j) :
    (extensionComplexity (convexHull ℝ (Set.range (moment d ∘ t))) : ℝ) ≤
      constant (d+1) * (Real.sqrt n * Real.log n) := by
  have hj := jump_gt (d+1)
  have h := moment_formulation d (by omega : 0 < n) hj (jump_large _) (jump_square _)
    ht (all_gaps (one_lt_mul_of_lt_of_le hj hj.le) ht hg)
  exact (Nat.cast_le.mpr (extensionComplexity_le h)).trans (cost_bound _ hn)

/-- In every dimension a fixed positive multiplicative gap gives the same
growth order, with the constant allowed to depend on dimension and gap. -/
theorem moment_adjacent (d : ℕ) (hQ : 1 < Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : Fin n → ℝ, (∀ i, 0 < t i) →
      (∀ i j, i.val + 1 = j.val → Q * t i ≤ t j) →
      ∃ m : ℕ, (m : ℝ) ≤ C * (Real.sqrt n * Real.log n) ∧
        HasExtendedFormulation (convexHull ℝ (Set.range (moment d ∘ t))) m := by
  obtain ⟨C, hp, hw⟩ := moment_fixed_gap d hQ
  exact ⟨C, hp, fun n hn t ht hg ↦ hw n hn t ht (all_gaps hQ ht hg)⟩

end FixedXC.Direct
