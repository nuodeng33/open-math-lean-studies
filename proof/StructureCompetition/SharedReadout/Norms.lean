module

public import StructureCompetition.SharedReadout.Transport
public import StructureCompetition.NormRobustness

/-!
# Finite lists for arbitrary norms

SHARED-READOUT.md §3. The quantitative constants in the two-sided
comparison use both changes: one for the norm on the target sphere
and one for the norm of the approximation error.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Real Set Module
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Actual readout vectors may depend on the target. The list may not. -/
def feasible (N : RealNorm E) (W : Space E) (A : Set (Space E)) (k : ℕ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ T : Fin k → A, ∀ x ∈ W, N x = 1 →
    ∃ i, ∃ y ∈ (T i).val, N (x-y) ≤ r

def normWidth (N : RealNorm E) (W : Space E) (A : Set (Space E)) (k : ℕ) : ℝ :=
  sInf {r | feasible N W A k r}

variable {N : RealNorm E} {V W : Space E} {A : Set (Space E)} {k : ℕ} {c C : ℝ}

lemma feasible_one (N : RealNorm E) (W : Space E) (hA : A.Nonempty)
    (hk : 0 < k) : feasible N W A k 1 := by
  obtain ⟨S,hS⟩ := hA
  refine ⟨zero_le_one,fun _ => ⟨S,hS⟩,?_⟩
  intro x _ hx
  exact ⟨⟨0,hk⟩,0,S.zero_mem,by rw [sub_zero,hx]⟩

lemma normWidth_le {r : ℝ} (h : feasible N W A k r) : normWidth N W A k ≤ r :=
  csInf_le ⟨0,fun _ hx => hx.1⟩ h

lemma normWidth_lower (hc : 0 < c) (hC : 0 < C)
    (h : ∀ x, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) (hA : A.Nonempty) (hk : 0 < k) :
    (c/C) * width W A k ≤ normWidth N W A k := by
  refine le_csInf ⟨1,feasible_one N W hA hk⟩ ?_
  rintro r ⟨hr,T,hT⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hC,mul_comm c,← le_div_iff₀ hc]
  refine (width_le_worst W T).trans (worst_le (by positivity) ?_)
  intro x hx
  have hx' : ‖(x:E)‖ = 1 := hx
  have hp : 0 < N (x:E) := by
    apply N.pos_of_ne_zero
    exact norm_ne_zero_iff.mp (hx'.trans_ne one_ne_zero)
  have hnorm : N ((N (x:E))⁻¹ • (x:E)) = 1 := by
    rw [N.map_smul',abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  obtain ⟨i,y,hy,he⟩ := hT _ (W.smul_mem _ x.property) hnorm
  refine ⟨i,(loss_le_dist ((T i).val.smul_mem (N (x:E)) hy)).trans ?_⟩
  rw [dist_eq_norm,le_div_iff₀ hc,mul_comm _ c]
  have hN := (h (x:E)).2
  rw [hx',mul_one] at hN
  have eq : N ((x:E) - N (x:E) • y) = N (x:E) * N ((N (x:E))⁻¹ • (x:E) - y) := by
    conv_rhs =>
      lhs
      rw [← abs_of_pos hp]
    rw [← N.map_smul',smul_sub,smul_inv_smul₀ hp.ne']
  exact (h _).1.trans (eq.trans_le ((mul_le_mul hN he (N.nonneg _) hC.le).trans_eq
    (mul_comm _ _)))

variable [FiniteDimensional ℝ E]

lemma feasible_of_menu (hc : 0 < c) (hC : 0 < C)
    (h : ∀ x, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) (hk : 0 < k)
    (W : Space E) (T : Fin k → A) :
    feasible N W A k ((C/c) * worst W (fun i => (T i).val)) := by
  let U := fun i => (T i).val
  refine ⟨mul_nonneg (by positivity) (worst_nonneg _ _),T,?_⟩
  intro x hx he
  have h₀ : x ≠ 0 := by
    intro h₀
    rw [h₀,N.map_zero] at he
    exact zero_ne_one he
  let z := (⟨‖x‖⁻¹ • x,W.smul_mem _ hx⟩ : W)
  have hz : ‖z‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) h₀
  obtain ⟨i,hi⟩ := chooseLoss_attained hk U (z:E)
  let y := (U i).starProjection x
  have hy : y ∈ U i := ((U i).orthogonalProjectionOnto x).property
  have hu : ‖x‖ ≤ 1/c := by
    rw [le_div_iff₀ hc,mul_comm]
    exact (h x).1.trans_eq he
  have h₁ : loss (U i) x = ‖x‖ * loss (U i) z := by
    conv_lhs => rw [show x = ‖x‖ • (z:E) from (smul_inv_smul₀ (norm_ne_zero_iff.mpr h₀) x).symm]
    rw [loss_smul,abs_norm]
  refine ⟨i,y,hy,(h (x-y)).2.trans ?_⟩
  change C * ‖x-(U i).starProjection x‖ ≤ _
  rw [← loss_norm,h₁]
  have hl := hi.trans_le (chooseLoss_le_worst hk U z hz)
  have hb := mul_le_mul hu hl (loss_nonneg _ _) (by positivity)
  refine (mul_le_mul_of_nonneg_left hb hC.le).trans_eq ?_
  unfold U
  ring

theorem normWidth_upper (hc : 0 < c) (hC : 0 < C)
    (h : ∀ x, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) (hA : A.Nonempty) (hk : 0 < k) :
    normWidth N W A k ≤ (C/c) * width W A k := by
  let : Nonempty A := hA.to_subtype
  have hp := div_pos hC hc
  rw [← div_le_iff₀' hp]
  refine le_ciInf fun T => (div_le_iff₀' hp).mpr ?_
  exact normWidth_le (feasible_of_menu hc hC h hk W T)

theorem normWidth_ambient (W : Space E) (hA : A.Nonempty) (hk : 0 < k) :
    normWidth (RealNorm.ofNormedSpace E) W A k = width W A k := by
  have h (x : E) : (1:ℝ) * ‖x‖ ≤ RealNorm.ofNormedSpace E x ∧
      RealNorm.ofNormedSpace E x ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact ⟨le_rfl,le_rfl⟩
  exact le_antisymm (by simpa using normWidth_upper (W := W) zero_lt_one zero_lt_one h hA hk)
    (by simpa using normWidth_lower (W := W) zero_lt_one zero_lt_one h hA hk)

theorem normWidth_pos (N : RealNorm E) (hA : A.Nonempty) (hδ : 0 < width W A 1)
    (hk : 0 < k) : 0 < normWidth N W A k := by
  obtain ⟨c,C,hc,hC,h⟩ := N.equiv_ambient
  exact (mul_pos (div_pos hc hC) (width_pos hA hk hδ)).trans_le
    (normWidth_lower hc hC h hA hk)

theorem reciprocal_order (N : RealNorm E) (h : V ≤ W)
    (hd : finrank ℝ V + 2 = finrank ℝ W) (ha : extendsThrough V W A)
    (hδ : 0 < width W A 1) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ k : ℕ, 0 < k →
      a / k ≤ normWidth N W A k ∧ normWidth N W A k ≤ b / k := by
  obtain ⟨c,C,hc,hC,hN⟩ := N.equiv_ambient
  refine ⟨c/C * width W A 1,C/c * (π/2),by positivity,by positivity,?_⟩
  intro k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hl : 1/(k:ℝ) ≤ sin (radius k) := by
    refine le_trans ?_ (mul_le_sin (radius_pos hk).le (radius_le_half_pi hk))
    apply le_of_eq
    unfold radius
    field_simp
  constructor
  · refine le_trans ?_ (normWidth_lower hc hC hN (family_exists ha) hk)
    rw [mul_div_assoc,show width W A 1 / k = width W A 1 * (1/k) by ring]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hl hδ.le).trans (width_lower (family_exists ha) hk W))
      (div_nonneg hc.le hC.le)
  · refine (normWidth_upper hc hC hN (family_exists ha) hk).trans ?_
    rw [mul_div_assoc,div_div]
    exact mul_le_mul_of_nonneg_left
      ((width_upper h hd ha hk).trans (sin_le (radius_pos hk).le)) (div_nonneg hC.le hc.le)

end
end StructureCompetition.SharedReadout
