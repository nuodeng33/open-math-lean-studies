module

public import MatrixCertificates.RationalHighObstruction
public import MatrixCertificates.Degree32RankWitness
public import MatrixCertificates.MultiplicationDichotomy

/-! Real and algebraic exact-degree boundaries in the sense of BELLMAN.md,
lines 3–13. All circuit weights are real. The identities defining the
algebraic boundary have rational coefficients. -/

@[expose] public section

namespace MultiplicationBudget.AlgebraicBoundary
open Polynomial

/-- Keep the leading coefficient nonzero, also at degree zero. -/
def exactOutputs (m r : ℕ) : Set (Fin (r+1) → ℝ) :=
  {v | v (Fin.last r) ≠ 0 ∧ v ∈ RationalChart.outputs m r}

def DenseAt (m r : ℕ) : Prop :=
  ∀ v : Fin (r+1) → ℝ, v (Fin.last r) ≠ 0 → v ∈ closure (exactOutputs m r)

def NoIdentity (m r : ℕ) : Prop :=
  ∀ q : MvPolynomial (Fin (r+1)) ℚ,
    (∀ v ∈ exactOutputs m r, MvPolynomial.aeval v q = 0) → q = 0

noncomputable def d (m : ℕ) := sSup {r | DenseAt m r}
noncomputable def D (m : ℕ) := sSup {r | NoIdentity m r}
noncomputable def gap (m : ℕ) := D m - d m

theorem exact_of_positive {m r : ℕ} (hr : 0 < r) :
    exactOutputs m r = RationalChart.outputs m r := by
  refine Set.Subset.antisymm (fun _ h => h.2) ?_
  intro v hv
  refine ⟨?_, hv⟩
  obtain ⟨p, n, _, _, deg, coeff⟩ := hv
  have pn : p ≠ 0 := by intro e; simp [e] at deg; omega
  rw [coeff]
  change p.coeff r ≠ 0
  rw [← deg, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr pn

theorem dense_zero (m : ℕ) : DenseAt m 0 := by
  intro v hv
  apply subset_closure
  refine ⟨hv, C (v 0), 0, Nat.zero_le _, .finish ?_, natDegree_C _, ?_⟩
  · have h : (1 : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
    simpa [smul_eq_C_mul] using (inputs ℝ).smul_mem (v 0) h
  · intro i
    fin_cases i
    simp

private theorem rational_identity_of_open {r : ℕ} {S : Set (Fin (r+1) → ℝ)}
    (op : IsOpen S) (ne : S.Nonempty) (q : MvPolynomial (Fin (r+1)) ℚ)
    (h : ∀ v ∈ S, MvPolynomial.aeval v q = 0) : q = 0 := by
  apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  rw [map_zero]
  apply Dimension.zero_of_vanish_on_open _ op ne
  intro v hv
  rw [MvPolynomial.eval_map]
  exact h v hv

theorem of_open {m r : ℕ} {S : Set (Fin (r+1) → ℝ)}
    (op : IsOpen S) (ne : S.Nonempty) (sub : S ⊆ exactOutputs m r) :
    NoIdentity m r :=
  fun q h => rational_identity_of_open op ne q fun v hv => h v (sub hv)

theorem of_dense {m r : ℕ} (hd : DenseAt m r) : NoIdentity m r := by
  intro q h
  let S : Set (Fin (r+1) → ℝ) := {v | v (Fin.last r) ≠ 0}
  have op : IsOpen S := isOpen_ne_fun (continuous_apply (Fin.last r)) continuous_const
  apply rational_identity_of_open op ⟨fun _ => 1, one_ne_zero⟩
  let p := MvPolynomial.map (algebraMap ℚ ℝ) q
  have sub : exactOutputs m r ⊆ {v | MvPolynomial.eval v p = 0} := by
    intro v hv
    change MvPolynomial.eval v (MvPolynomial.map _ q) = 0
    rw [MvPolynomial.eval_map]
    exact h v hv
  have closed : closure (exactOutputs m r) ⊆ {v | MvPolynomial.eval v p = 0} :=
    closure_minimal sub (isClosed_eq (MvPolynomial.continuous_eval p) continuous_const)
  intro v hv
  have eq : MvPolynomial.eval v p = 0 := closed (hd v hv)
  rw [show p = MvPolynomial.map (algebraMap ℚ ℝ) q from rfl, MvPolynomial.eval_map] at eq
  exact eq

theorem le_pow {m r : ℕ} (h : NoIdentity m r) : r ≤ 2^m := by
  by_contra! far
  apply one_ne_zero (α := MvPolynomial (Fin (r+1)) ℚ)
  apply h
  rintro v ⟨_, p, n, hn, prog, deg, _⟩
  have hp := Normal.remaining_bound prog 1 inputs_degree_le_one
  have hpow : 2^n ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide) hn
  omega

theorem D_greatest (m : ℕ) : IsGreatest {r | NoIdentity m r} (D m) := by
  have b : BddAbove {r | NoIdentity m r} := ⟨2^m, fun _ h => le_pow h⟩
  exact ⟨Nat.sSup_mem ⟨0, of_dense (dense_zero m)⟩ b, fun _ h => le_csSup b h⟩

theorem d_greatest (m : ℕ) : IsGreatest {r | DenseAt m r} (d m) := by
  have b : BddAbove {r | DenseAt m r} := ⟨2^m, fun _ h => le_pow (of_dense h)⟩
  exact ⟨Nat.sSup_mem ⟨0, dense_zero m⟩ b, fun _ h => le_csSup b h⟩

theorem d_le_D (m : ℕ) : d m ≤ D m :=
  (D_greatest m).2 (of_dense (d_greatest m).1)

theorem d_add_gap (m : ℕ) : d m + gap m = D m := Nat.add_sub_of_le (d_le_D m)

theorem dense_six_iff (r : ℕ) : DenseAt 6 r ↔ SixDenseAt r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hz : exactOutputs 6 0 ⊆ Upper.coefficientOutputs 0 := fun _ h => h.2
    exact ⟨fun _ v hv => closure_mono hz (dense_zero 6 v hv), fun _ => dense_zero 6⟩
  · unfold DenseAt
    rw [exact_of_positive hr]
    rfl

theorem d_six : d 6 = dSix := by
  have hs : {r | DenseAt 6 r} = {r | SixDenseAt r} := Set.ext fun r => dense_six_iff r
  rw [d, hs, dSix]

/-- Any one of the three actual families supplies the lower bound. -/
theorem six_at_thirty_two : NoIdentity 6 32 := by
  obtain ⟨U,op,ne,allU⟩ := Rank32.exact_degree_open_image .product20
  apply of_open op ne
  rw [exact_of_positive (by decide : 0 < 32)]
  intro v hv
  obtain ⟨w,rfl,deg,prog⟩ := allU v hv
  exact ⟨_,6,le_rfl,prog,deg,fun _ => rfl⟩

/-- At every larger exact degree the relation itself is rational. -/
theorem six_greatest : IsGreatest {r | NoIdentity 6 r} 32 := by
  refine ⟨six_at_thirty_two, ?_⟩
  intro r h
  by_contra! hr
  obtain ⟨q,nz,van⟩ := RationalChart.six_obstruction r hr
  exact nz (h q fun v hv => van v hv.2)

theorem D_six : D 6 = 32 := six_greatest.csSup_eq

/-- The asymptotic deficit and the real-algebraic gap differ by four
at this budget. The two cases remain separated by real density. -/
theorem deficit_and_gap_six :
    6^2 - d 6 = 4 + gap 6 ∧
    (gap 6 = 0 ↔ SixDenseAt 32) ∧
    (gap 6 = 2 ↔ ¬ SixDenseAt 32) := by
  rw [gap, D_six, d_six, ← dSix_eq_thirty_two_iff]
  rcases dSix_eq_thirty_or_thirty_two with h | h <;> omega

end MultiplicationBudget.AlgebraicBoundary
