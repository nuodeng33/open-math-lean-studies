module

public import DropUnion.TaylorSphereLimits

/-! DROP-FLAG §5; DROP-B §4; DROP-UNION §§2–3:
1. Cauchy–Schwarz `P₃₂,₃₂` collar perpendicular section `collarSection p : Mat33 → E32`:
   globally continuous, perpendicular to `subspaceOfProj P` on `Gr8`, equal to `e32` on `Gr8Pi31`,
   with `collarSection p P = 0 ↔ matVec33 P p = p` and strict collar separation
   `2 * collarDelta p ≤ P 32 32` at every zero (`collarSection p Q = p' - matVec33 Q p'` on
   `collarDelta p ≤ Q 32 32`).
2. Unit normalization & Stiefel/Grassmannian shortest-rotation retraction builder from any
   nonvanishing perpendicular section extending `e32` on `Ω ∩ Gr8Pi31`.
3. 25D Euclidean half-space 3-sided box retraction `box3SideRetract` on `[0, 2] × [-1, 1]²⁴`
   eliminating finite zeros connected to A and C half-space boundary edges (`τ = 0` outside `D`).
4. 25D Euclidean opposite-sign dipole cancellation `cancelledDipole25` on `[-2, 2] × [-1, 1]²⁴`
   agreeing pointwise on `∂([-2, 2] × [-1, 1]²⁴)` with `(t² - 1, y)` and nowhere zero on
   `[-2, 2] × [-1, 1]²⁴`. -/
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Filter Topology Set Metric
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section

/-! ### Part I: Cauchy–Schwarz `P 32 32` Grassmannian Collar Section -/

/-- Continuous clamping onto `[0, 1]`. -/
def clamp01 (x : ℝ) : ℝ :=
  max 0 (min 1 x)

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

lemma clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x :=
  le_max_left 0 _

lemma clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 x)

lemma clamp01_of_le_zero {x : ℝ} (hx : x ≤ 0) : clamp01 x = 0 := by
  unfold clamp01
  rw [min_eq_right (hx.trans zero_le_one), max_eq_left hx]

lemma clamp01_of_one_le {x : ℝ} (hx : 1 ≤ x) : clamp01 x = 1 := by
  unfold clamp01
  rw [min_eq_left hx, max_eq_right zero_le_one]

/-- Cauchy–Schwarz inequality for `dot33` on `E32`. -/
theorem dot33_sq_le_normSq33_mul (x y : E32) :
    (dot33 x y) ^ 2 ≤ normSq33 x * normSq33 y := by
  by_cases hx0 : normSq33 x = 0
  · have hzero : x = 0 := (normSq33_eq_zero_iff x).mp hx0
    subst hzero
    have hd0 : dot33 0 y = 0 := by simp [dot33]
    rw [hd0, hx0]
    norm_num
  · have hx_pos : 0 < normSq33 x := lt_of_le_of_ne (normSq33_nonneg x) (Ne.symm hx0)
    let t : ℝ := dot33 x y / normSq33 x
    have hnn : 0 ≤ normSq33 (y - t • x) := normSq33_nonneg (y - t • x)
    have hexp : normSq33 (y - t • x) =
        normSq33 y - 2 * t * dot33 x y + t ^ 2 * normSq33 x := by
      unfold normSq33
      rw [dot33_sub_left, dot33_sub_right, dot33_sub_right, dot33_smul_left, dot33_smul_right,
        dot33_smul_left, dot33_smul_right, dot33_comm y x]
      ring
    rw [hexp] at hnn
    have hmul : 0 ≤ normSq33 x * (normSq33 y - 2 * t * dot33 x y + t ^ 2 * normSq33 x) :=
      mul_nonneg hx_pos.le hnn
    have hsimp : normSq33 x * (normSq33 y - 2 * t * dot33 x y + t ^ 2 * normSq33 x) =
        normSq33 x * normSq33 y - (dot33 x y) ^ 2 := by
      dsimp only [t]
      field_simp [hx0]
      ring
    linarith only [hmul, hsimp]

lemma normSq33_matVec33_e32 {P : Mat33} (hP : P ∈ Gr8) :
    normSq33 (matVec33 P e32) = P (Fin.last 32) (Fin.last 32) := by
  obtain ⟨hsym, hidem⟩ := mem_Gr8_symm_idem hP
  unfold normSq33
  rw [dot33_matVec33_symm hsym, ← matVec33_matMul33, hidem, e32, dot33_ebasis_left]
  unfold matVec33 ebasis
  simp

/-- Normalized target `p' = (p₃₂)⁻¹ • p` with top coordinate `1` when `p₃₂ ≠ 0`. -/
def normTopTarget (p : E32) : E32 :=
  (p (Fin.last 32))⁻¹ • p

lemma normTopTarget_last {p : E32} (hp : p (Fin.last 32) ≠ 0) :
    normTopTarget p (Fin.last 32) = 1 := by
  unfold normTopTarget
  dsimp only [Pi.smul_apply, smul_eq_mul]
  exact inv_mul_cancel₀ hp

lemma dot33_e32_sub_normTopTarget {p : E32} (hp : p (Fin.last 32) ≠ 0) :
    dot33 e32 (normTopTarget p - e32) = 0 := by
  rw [dot33_comm, dot33_sub_left, dot33_e32_right, dot33_e32_right, normTopTarget_last hp]
  unfold e32 ebasis
  simp

lemma normSq33_normTopTarget {p : E32} (hp : p (Fin.last 32) ≠ 0) :
    normSq33 (normTopTarget p) = 1 + normSq33 (normTopTarget p - e32) := by
  have hsplit : normTopTarget p = e32 + (normTopTarget p - e32) := by abel
  conv_lhs => rw [hsplit]
  unfold normSq33
  rw [dot33_add_left, dot33_add_right, dot33_add_right, dot33_e32_sub_normTopTarget hp,
    dot33_comm (normTopTarget p - e32) e32, dot33_e32_sub_normTopTarget hp]
  have he : dot33 e32 e32 = 1 := normSq33_e32
  rw [he]
  ring

/-- Cauchy–Schwarz collar threshold `δ₀(p) = 1 / (2 * (1 + ‖p' - e₃₂‖²)) > 0`. -/
def collarDelta (p : E32) : ℝ :=
  1 / (2 * (1 + normSq33 (normTopTarget p - e32)))

lemma collarDelta_pos (p : E32) : 0 < collarDelta p := by
  unfold collarDelta
  have hnn : 0 ≤ normSq33 (normTopTarget p - e32) := normSq33_nonneg _
  positivity

/-- Cutoff `χ(p, P) = clamp01 (1 - P₃₂,₃₂ / δ₀(p))`. -/
def collarCutoff (p : E32) (P : Mat33) : ℝ :=
  clamp01 (1 - P (Fin.last 32) (Fin.last 32) / collarDelta p)

/-- Global perpendicular collar section `(I - P)(χ e₃₂ + (1 - χ) p')` (`DROP-B` §4, `DROP-UNION` §3). -/
def collarSection (p : E32) (P : Mat33) : E32 :=
  let χ := collarCutoff p P
  let p' := normTopTarget p
  χ • (e32 - matVec33 P e32) + (1 - χ) • (p' - matVec33 P p')

theorem continuous_collarSection (p : E32) : Continuous (collarSection p) := by
  have hcont_P32 : Continuous (fun P : Mat33 => P (Fin.last 32) (Fin.last 32)) :=
    (continuous_apply (Fin.last 32)).comp (continuous_apply (Fin.last 32))
  have hcont_χ : Continuous (collarCutoff p) :=
    continuous_clamp01.comp (continuous_const.sub (hcont_P32.div_const (collarDelta p)))
  have hcont_mv : ∀ v : E32, Continuous (fun P : Mat33 => matVec33 P v) := by
    intro v
    exact pmap_continuous (pmap_matVec33.comp (PMap.id.prod (PMap.const v)))
  exact (hcont_χ.smul (continuous_const.sub (hcont_mv e32))).add
    ((continuous_const.sub hcont_χ).smul (continuous_const.sub (hcont_mv (normTopTarget p))))

theorem collarSection_perp (p : E32) {P : Mat33} (hP : P ∈ Gr8) :
    matVec33 P (collarSection p P) = 0 := by
  change matVec33Lin P (collarSection p P) = 0
  unfold collarSection
  rw [map_add, map_smul, map_smul]
  change collarCutoff p P • matVec33 P (e32 - matVec33 P e32) +
    (1 - collarCutoff p P) • matVec33 P (normTopTarget p - matVec33 P (normTopTarget p)) = 0
  rw [matVec33_sub_self_perp hP e32, matVec33_sub_self_perp hP (normTopTarget p),
    smul_zero, smul_zero, add_zero]

theorem collarSection_eq_e32_on_Gr8Pi31 (p : E32) {P : Mat33} (hP : P ∈ Gr8Pi31) :
    collarSection p P = e32 := by
  have h32 : P (Fin.last 32) (Fin.last 32) = 0 := (mem_Gr8Pi31_iff P).mp hP |>.2
  have hmve : matVec33 P e32 = 0 := (mem_Gr8Pi31_iff_matVec33_e32 P).mp hP |>.2
  have hχ : collarCutoff p P = 1 := by
    unfold collarCutoff
    rw [h32, zero_div, sub_zero]
    exact clamp01_of_one_le le_rfl
  unfold collarSection
  dsimp only []
  rw [hχ, hmve, sub_zero, one_smul, sub_self, zero_smul, add_zero]

theorem collarSection_eq_away_collar (p : E32) {P : Mat33}
    (hP32 : collarDelta p ≤ P (Fin.last 32) (Fin.last 32)) :
    collarSection p P = normTopTarget p - matVec33 P (normTopTarget p) := by
  have hδ : 0 < collarDelta p := collarDelta_pos p
  have hdiv : 1 ≤ P (Fin.last 32) (Fin.last 32) / collarDelta p :=
    (one_le_div hδ).mpr hP32
  have hχ : collarCutoff p P = 0 := by
    unfold collarCutoff
    exact clamp01_of_le_zero (by linarith only [hdiv])
  unfold collarSection
  dsimp only []
  rw [hχ, zero_smul, sub_zero, one_smul, zero_add]

/-- **Exact Cauchy–Schwarz Zero Characterization of `collarSection`**:
For any `p : E32` with `p₃₂ > 0` and any `P ∈ Gr8`:
1. If `collarSection p P = 0`, then `2 * collarDelta p ≤ P₃₂,₃₂` (strictly away from the collar!)
   and `matVec33 P p = p`.
2. Conversely, if `matVec33 P p = p`, then `2 * collarDelta p ≤ P₃₂,₃₂` and `collarSection p P = 0`. -/
theorem collarSection_zero_iff {p : E32} (hp : 0 < p (Fin.last 32)) {P : Mat33} (hP : P ∈ Gr8) :
    (collarSection p P = 0 ↔ matVec33 P p = p) ∧
    (collarSection p P = 0 → 2 * collarDelta p ≤ P (Fin.last 32) (Fin.last 32)) := by
  have hp_ne : p (Fin.last 32) ≠ 0 := hp.ne'
  obtain ⟨hsym, _⟩ := mem_Gr8_symm_idem hP
  let χ := collarCutoff p P
  let p' := normTopTarget p
  let v : E32 := χ • e32 + (1 - χ) • p'
  have hw_eq : collarSection p P = v - matVec33 P v := by
    unfold collarSection
    dsimp only [χ, p', v]
    change χ • (e32 - matVec33 P e32) + (1 - χ) • (p' - matVec33 P p') =
      (χ • e32 + (1 - χ) • p') - matVec33Lin P (χ • e32 + (1 - χ) • p')
    rw [map_add, map_smul, map_smul]
    ext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, matVec33Lin_apply]
    ring
  have hbound_of_Pv : matVec33 P v = v → 2 * collarDelta p ≤ P (Fin.last 32) (Fin.last 32) := by
    intro hPv
    have hv_last : v (Fin.last 32) = 1 := by
      dsimp only [v, p']
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, normTopTarget_last hp_ne]
      have he1 : e32 (Fin.last 32) = 1 := by simp [e32, ebasis]
      rw [he1]
      ring
    have hdot1 : dot33 (matVec33 P e32) v = 1 := by
      rw [dot33_matVec33_symm hsym, hPv, e32, dot33_ebasis_left, hv_last]
    have hcs := dot33_sq_le_normSq33_mul (matVec33 P e32) v
    rw [hdot1, one_pow, normSq33_matVec33_e32 hP] at hcs
    have hv_split : v = e32 + (1 - χ) • (p' - e32) := by
      ext k; dsimp only [v]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hv_norm : normSq33 v ≤ 1 + normSq33 (p' - e32) := by
      rw [hv_split]
      unfold normSq33
      rw [dot33_add_left, dot33_add_right, dot33_add_right, dot33_smul_right, dot33_smul_left,
        dot33_smul_left, dot33_smul_right, dot33_e32_sub_normTopTarget hp_ne,
        dot33_comm (p' - e32) e32, dot33_e32_sub_normTopTarget hp_ne]
      have he : dot33 e32 e32 = 1 := normSq33_e32
      rw [he]
      have hχ0 : 0 ≤ χ := clamp01_nonneg _
      have hχ1 : χ ≤ 1 := clamp01_le_one _
      have hsq_le : (1 - χ) * (1 - χ) ≤ 1 := by nlinarith only [hχ0, hχ1]
      have hnn : 0 ≤ dot33 (p' - e32) (p' - e32) := normSq33_nonneg _
      nlinarith only [hsq_le, hnn]
    have hP_nn : 0 ≤ P (Fin.last 32) (Fin.last 32) := by
      rw [← normSq33_matVec33_e32 hP]; exact normSq33_nonneg _
    have h1 : 1 ≤ P (Fin.last 32) (Fin.last 32) * (1 + normSq33 (p' - e32)) :=
      hcs.trans (mul_le_mul_of_nonneg_left hv_norm hP_nn)
    have hpos : 0 < 1 + normSq33 (p' - e32) := by linarith only [normSq33_nonneg (p' - e32)]
    unfold collarDelta
    change 2 * (1 / (2 * (1 + normSq33 (p' - e32)))) ≤ P (Fin.last 32) (Fin.last 32)
    have h2 : 2 * (1 / (2 * (1 + normSq33 (p' - e32)))) = 1 / (1 + normSq33 (p' - e32)) := by
      field_simp [hpos.ne']
    rw [h2, div_le_iff₀ hpos]
    linarith only [h1]
  have hforward : collarSection p P = 0 →
      2 * collarDelta p ≤ P (Fin.last 32) (Fin.last 32) ∧ matVec33 P p = p := by
    intro hw0
    rw [hw_eq] at hw0
    have hPv : matVec33 P v = v := (sub_eq_zero.mp hw0).symm
    have h2δ : 2 * collarDelta p ≤ P (Fin.last 32) (Fin.last 32) := hbound_of_Pv hPv
    have hδ_le : collarDelta p ≤ P (Fin.last 32) (Fin.last 32) := by
      linarith only [h2δ, collarDelta_pos p]
    have hw_away := collarSection_eq_away_collar p hδ_le
    rw [hw_eq, hPv, sub_self] at hw_away
    have hp'_fix : matVec33 P p' = p' := (sub_eq_zero.mp hw_away.symm).symm
    have hp_eq : p = p (Fin.last 32) • p' := by
      dsimp only [p', normTopTarget]
      rw [smul_smul, mul_inv_cancel₀ hp_ne, one_smul]
    refine ⟨h2δ, ?_⟩
    conv_lhs => rw [hp_eq]
    change matVec33Lin P (p (Fin.last 32) • p') = p
    rw [map_smul]
    change p (Fin.last 32) • matVec33 P p' = p
    rw [hp'_fix, ← hp_eq]
  refine ⟨⟨fun h => (hforward h).2, fun hPp => ?_⟩, fun h => (hforward h).1⟩
  have hp'_fix : matVec33 P p' = p' := by
    dsimp only [p', normTopTarget]
    change matVec33Lin P ((p (Fin.last 32))⁻¹ • p) = (p (Fin.last 32))⁻¹ • p
    rw [map_smul]
    change (p (Fin.last 32))⁻¹ • matVec33 P p = (p (Fin.last 32))⁻¹ • p
    rw [hPp]
  have hdot1 : dot33 (matVec33 P e32) p' = 1 := by
    rw [dot33_matVec33_symm hsym, hp'_fix, e32, dot33_ebasis_left]
    exact normTopTarget_last hp_ne
  have hcs := dot33_sq_le_normSq33_mul (matVec33 P e32) p'
  rw [hdot1, one_pow, normSq33_matVec33_e32 hP, normSq33_normTopTarget hp_ne] at hcs
  have hpos : 0 < 1 + normSq33 (p' - e32) := by linarith only [normSq33_nonneg (p' - e32)]
  have hδ_le : collarDelta p ≤ P (Fin.last 32) (Fin.last 32) := by
    unfold collarDelta
    change 1 / (2 * (1 + normSq33 (p' - e32))) ≤ P (Fin.last 32) (Fin.last 32)
    rw [div_le_iff₀ (by positivity)]
    linarith only [hcs]
  rw [collarSection_eq_away_collar p hδ_le, hp'_fix, sub_self]

/-! ### Part II: Unit Normalization & Stiefel/Grassmannian Retractions -/

/-- Normalization `u(P) = ‖w(P)‖⁻¹ • w(P)` of any nonvanishing perpendicular section `w` on `Ω ⊆ Gr8`
extending `e32` on `Ω ∩ Gr8Pi31`, together with the resulting Grassmannian retraction `Ω → Gr8Pi31`
and framed Stiefel retraction `Ω_hat → V₈(Π₃₁)`. -/
theorem grassmann_and_stiefel_retraction_of_nonvanishing_perp_section
    {Ω : Set Mat33} (hΩ : Ω ⊆ Gr8)
    {w : Mat33 → E32}
    (hw_cont : ContinuousOn w Ω)
    (hw_perp : ∀ P ∈ Ω, matVec33 P (w P) = 0)
    (hw_nz : ∀ P ∈ Ω, w P ≠ 0)
    (hw_D : ∀ P ∈ Ω, P ∈ Gr8Pi31 → w P = e32) :
    (∃ u : Mat33 → E32,
      ContinuousOn u Ω ∧
      (∀ P ∈ Ω, normSq33 (u P) = 1) ∧
      (∀ P ∈ Ω, matVec33 P (u P) = 0) ∧
      (∀ P ∈ Ω, P ∈ Gr8Pi31 → u P = e32)) ∧
    (∃ Ψ : Mat33 → Mat33,
      ContinuousOn Ψ Ω ∧
      (∀ P ∈ Ω, Ψ P ∈ Gr8Pi31) ∧
      (∀ P ∈ Ω, P ∈ Gr8Pi31 → Ψ P = P)) ∧
    (let Ω_hat := {F : Fin 8 → E32 | IsFrame8 F ∧ projOfFrame F ∈ Ω}
     ∃ Φ : (Fin 8 → E32) → (Fin 8 → E32),
      ContinuousOn Φ Ω_hat ∧
      (∀ F ∈ Ω_hat, IsFrame8Pi31 (Φ F)) ∧
      (∀ F ∈ Ω_hat, (∀ i : Fin 8, inPi31 (F i)) → Φ F = F)) := by
  let u : Mat33 → E32 := fun P => (norm33 (w P))⁻¹ • w P
  have hnorm_pos : ∀ P ∈ Ω, 0 < norm33 (w P) := by
    intro P hP
    unfold norm33
    refine Real.sqrt_pos.mpr ?_
    exact lt_of_le_of_ne (normSq33_nonneg (w P))
      (fun h => hw_nz P hP ((normSq33_eq_zero_iff (w P)).mp h.symm))
  have hcont_normSq : ContinuousOn (fun P => normSq33 (w P)) Ω := by
    unfold normSq33 dot33
    have hterm : ∀ k : Fin 33, ContinuousOn (fun P => w P k * w P k) Ω := fun k =>
      ((continuous_apply k).comp_continuousOn hw_cont).mul
        ((continuous_apply k).comp_continuousOn hw_cont)
    have hsum : ∀ s : Finset (Fin 33), ContinuousOn (fun P => ∑ k ∈ s, w P k * w P k) Ω := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert j s hjs ih =>
        have heq : (fun P => ∑ k ∈ insert j s, w P k * w P k) =
            fun P => w P j * w P j + ∑ k ∈ s, w P k * w P k := by
          funext P; exact Finset.sum_insert hjs
        rw [heq]
        exact (hterm j).add ih
    exact hsum Finset.univ
  have hu_cont : ContinuousOn u Ω := by
    have hcont_norm : ContinuousOn (fun P => norm33 (w P)) Ω :=
      Real.continuous_sqrt.comp_continuousOn hcont_normSq
    have hcont_inv : ContinuousOn (fun P => (norm33 (w P))⁻¹) Ω :=
      hcont_norm.inv₀ fun P hP => (hnorm_pos P hP).ne'
    exact hcont_inv.smul hw_cont
  have hu_unit : ∀ P ∈ Ω, normSq33 (u P) = 1 := by
    intro P hP
    have hpos := hnorm_pos P hP
    dsimp only [u]
    unfold normSq33
    rw [dot33_smul_left, dot33_smul_right]
    change (norm33 (w P))⁻¹ * ((norm33 (w P))⁻¹ * normSq33 (w P)) = 1
    have hsq : norm33 (w P) * norm33 (w P) = normSq33 (w P) :=
      Real.mul_self_sqrt (normSq33_nonneg (w P))
    field_simp [hpos.ne']
    linarith only [hsq]
  have hu_perp : ∀ P ∈ Ω, matVec33 P (u P) = 0 := by
    intro P hP
    dsimp only [u]
    change matVec33Lin P ((norm33 (w P))⁻¹ • w P) = 0
    rw [map_smul]
    change (norm33 (w P))⁻¹ • matVec33 P (w P) = 0
    rw [hw_perp P hP, smul_zero]
  have hu_D : ∀ P ∈ Ω, P ∈ Gr8Pi31 → u P = e32 := by
    intro P hP hD
    dsimp only [u]
    rw [hw_D P hP hD]
    unfold norm33
    rw [normSq33_e32, Real.sqrt_one, inv_one, one_smul]
  refine ⟨⟨u, hu_cont, hu_unit, hu_perp, hu_D⟩,
    ⟨fun P => matMul33 (matMul33 (rodriguezMat (u P) e32) P) (matTr33 (rodriguezMat (u P) e32)),
     shortest_rotation_grassmann_retraction hΩ hu_cont hu_unit hu_perp hu_D⟩, ?_⟩
  intro Ω_hat
  let u_hat : (Fin 8 → E32) → E32 := fun F => u (projOfFrame F)
  have hframes : ∀ F ∈ Ω_hat, IsFrame8 F := fun F hF => hF.1
  have huhat_cont : ContinuousOn u_hat Ω_hat :=
    hu_cont.comp cont_projOfFrame.continuousOn (fun F hF => hF.2)
  have huhat_unit : ∀ F ∈ Ω_hat, normSq33 (u_hat F) = 1 :=
    fun F hF => hu_unit (projOfFrame F) hF.2
  have huhat_perp : ∀ F ∈ Ω_hat, ∀ i : Fin 8, dot33 (u_hat F) (F i) = 0 := by
    intro F hF i
    have hm0 : matVec33 (projOfFrame F) (u_hat F) = 0 := hu_perp (projOfFrame F) hF.2
    exact ((matVec33_projOfFrame_eq_zero_iff hF.1 (u_hat F)).mp hm0)
      (F i) (Submodule.subset_span ⟨i, rfl⟩)
  have huhat_D : ∀ F ∈ Ω_hat, (∀ i : Fin 8, inPi31 (F i)) → u_hat F = e32 := by
    intro F hF hpi
    exact hu_D (projOfFrame F) hF.2 ⟨F, ⟨hF.1, hpi⟩, rfl⟩
  exact ⟨fun F i => rodriguez (u_hat F) e32 (F i),
    shortest_rotation_stiefel_retraction hframes huhat_cont huhat_unit huhat_perp huhat_D⟩

/-! ### Part III: 25D Half-Space 3-Sided Box Retraction (`box3SideRetract`) -/

/-- `ℓ^∞` norm on `ℝ²⁴` (`Fin 24 → ℝ`). -/
def supNorm24 (y : Fin 24 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |y i|)

lemma continuous_supNorm24 : Continuous supNorm24 := by
  unfold supNorm24
  have haux : ∀ (s : Finset (Fin 24)) (hs : s.Nonempty),
      Continuous (fun y : Fin 24 → ℝ => s.sup' hs (fun i => |y i|)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
    | @insert j s hjs ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs_ne
      · have heq : (fun y : Fin 24 → ℝ => ({j} : Finset (Fin 24)).sup'
            (Finset.singleton_nonempty j) (fun i => |y i|)) = fun y => |y j| := by
          funext y; simp
        simpa only [Finset.insert_empty] using heq ▸ (continuous_abs.comp (continuous_apply j))
      · have heq : (fun y : Fin 24 → ℝ => (insert j s).sup' (Finset.insert_nonempty j s)
            (fun i => |y i|)) =
            fun y => max |y j| (s.sup' hs_ne (fun i => |y i|)) := by
          funext y
          exact Finset.sup'_insert hs_ne (fun i => |y i|)
        rw [heq]
        exact (continuous_abs.comp (continuous_apply j)).max (ih hs_ne)
  exact haux Finset.univ Finset.univ_nonempty

lemma abs_le_supNorm24 (y : Fin 24 → ℝ) (i : Fin 24) : |y i| ≤ supNorm24 y :=
  Finset.le_sup' (fun j => |y j|) (Finset.mem_univ i)

lemma supNorm24_nonneg (y : Fin 24 → ℝ) : 0 ≤ supNorm24 y :=
  (abs_nonneg (y 0)).trans (abs_le_supNorm24 y 0)

lemma supNorm24_le_iff {y : Fin 24 → ℝ} {c : ℝ} :
    supNorm24 y ≤ c ↔ ∀ i : Fin 24, |y i| ≤ c := by
  unfold supNorm24
  rw [Finset.sup'_le_iff]
  exact ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩

lemma supNorm24_smul {a : ℝ} (ha : 0 ≤ a) (y : Fin 24 → ℝ) :
    supNorm24 (a • y) = a * supNorm24 y := by
  apply le_antisymm
  · rw [supNorm24_le_iff]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (abs_le_supNorm24 y i) ha
  · by_cases ha0 : a = 0
    · subst ha0; simp [supNorm24_nonneg]
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      rw [← le_div_iff₀' hap, supNorm24_le_iff]
      intro i
      rw [le_div_iff₀' hap]
      have hi := abs_le_supNorm24 (a • y) i
      simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha] using hi

lemma supNorm24_eq_zero_iff (y : Fin 24 → ℝ) : supNorm24 y = 0 ↔ y = 0 := by
  constructor
  · intro h
    ext i
    have hi : |y i| ≤ 0 := h ▸ abs_le_supNorm24 y i
    exact abs_nonpos_iff.mp hi
  · rintro rfl
    apply le_antisymm
    · rw [supNorm24_le_iff]; intro i; simp
    · exact supNorm24_nonneg 0

/-- Half-space 25-tube `[0, 2] × [-1, 1]²⁴` meeting a half-space edge at `{0} × [-1, 1]²⁴`. -/
def TubeHalf25 : Set (ℝ × (Fin 24 → ℝ)) :=
  {z | 0 ≤ z.1 ∧ z.1 ≤ 2 ∧ supNorm24 z.2 ≤ 1}

/-- The three non-edge sides `({2} × [-1, 1]²⁴) ∪ ([0, 2] × ∂([-1, 1]²⁴))` of `TubeHalf25`. -/
def TubeHalf3Sides : Set (ℝ × (Fin 24 → ℝ)) :=
  {z | z ∈ TubeHalf25 ∧ (z.1 = 2 ∨ supNorm24 z.2 = 1)}

/-- Radial retraction from `(-1, 0)` onto `TubeHalf3Sides` (division-safe on `t ≥ 0` since
`max (supNorm24 y) ((t + 1) / 3) ≥ 1 / 3 > 0`). -/
def box3SideRetract (z : ℝ × (Fin 24 → ℝ)) : ℝ × (Fin 24 → ℝ) :=
  let m := max (supNorm24 z.2) ((z.1 + 1) / 3)
  (-1 + (z.1 + 1) / m, m⁻¹ • z.2)

theorem box3SideRetract_spec :
    ContinuousOn box3SideRetract TubeHalf25 ∧
    (∀ z ∈ TubeHalf25, box3SideRetract z ∈ TubeHalf3Sides) ∧
    (∀ z ∈ TubeHalf3Sides, box3SideRetract z = z) := by
  have hm_pos : ∀ z ∈ TubeHalf25, 0 < max (supNorm24 z.2) ((z.1 + 1) / 3) := by
    intro z hz
    have h1 : (1 : ℝ) / 3 ≤ (z.1 + 1) / 3 := by linarith only [hz.1]
    exact lt_of_lt_of_le (by norm_num) (h1.trans (le_max_right _ _))
  have hm_le_one : ∀ z ∈ TubeHalf25, max (supNorm24 z.2) ((z.1 + 1) / 3) ≤ 1 := by
    intro z hz
    exact max_le hz.2.2 (by linarith only [hz.2.1])
  have hcont_m : Continuous (fun z : ℝ × (Fin 24 → ℝ) => max (supNorm24 z.2) ((z.1 + 1) / 3)) :=
    (continuous_supNorm24.comp continuous_snd).max
      ((continuous_fst.add continuous_const).div_const 3)
  have hcont : ContinuousOn box3SideRetract TubeHalf25 := by
    have hminv : ContinuousOn (fun z : ℝ × (Fin 24 → ℝ) =>
        (max (supNorm24 z.2) ((z.1 + 1) / 3))⁻¹) TubeHalf25 :=
      hcont_m.continuousOn.inv₀ fun z hz => (hm_pos z hz).ne'
    have h1 : ContinuousOn (fun z : ℝ × (Fin 24 → ℝ) =>
        -1 + (z.1 + 1) / max (supNorm24 z.2) ((z.1 + 1) / 3)) TubeHalf25 :=
      continuousOn_const.add
        (((continuous_fst.add continuous_const).continuousOn).mul hminv |>.congr
          fun z _ => div_eq_mul_inv _ _)
    have h2 : ContinuousOn (fun z : ℝ × (Fin 24 → ℝ) =>
        (max (supNorm24 z.2) ((z.1 + 1) / 3))⁻¹ • z.2) TubeHalf25 :=
      hminv.smul continuous_snd.continuousOn
    exact h1.prodMk h2
  refine ⟨hcont, fun z hz => ?_, fun z hz => ?_⟩
  · let m := max (supNorm24 z.2) ((z.1 + 1) / 3)
    have hmp : 0 < m := hm_pos z hz
    have hm1 : m ≤ 1 := hm_le_one z hz
    have hdiv_ge : z.1 + 1 ≤ (z.1 + 1) / m := by
      rw [le_div_iff₀ hmp]
      have hzp : 0 ≤ z.1 + 1 := by linarith only [hz.1]
      nlinarith only [hzp, hm1]
    have hdiv_le : (z.1 + 1) / m ≤ 3 := by
      rw [div_le_iff₀ hmp]
      have hmr : (z.1 + 1) / 3 ≤ m := le_max_right _ _
      linarith only [hmr]
    have hsup_le : supNorm24 (m⁻¹ • z.2) ≤ 1 := by
      rw [supNorm24_smul (inv_nonneg.mpr hmp.le)]
      have hml : supNorm24 z.2 ≤ m := le_max_left _ _
      calc m⁻¹ * supNorm24 z.2 ≤ m⁻¹ * m := mul_le_mul_of_nonneg_left hml (inv_nonneg.mpr hmp.le)
        _ = 1 := inv_mul_cancel₀ hmp.ne'
    refine ⟨⟨show 0 ≤ -1 + (z.1 + 1) / m by linarith only [hz.1, hdiv_ge],
      show -1 + (z.1 + 1) / m ≤ 2 by linarith only [hdiv_le], hsup_le⟩, ?_⟩
    rcases max_choice (supNorm24 z.2) ((z.1 + 1) / 3) with hmax | hmax
    · right
      dsimp only [box3SideRetract]
      change supNorm24 (m⁻¹ • z.2) = 1
      rw [supNorm24_smul (inv_nonneg.mpr hmp.le), ← hmax, inv_mul_cancel₀ hmp.ne']
    · left
      dsimp only [box3SideRetract]
      change -1 + (z.1 + 1) / m = 2
      have h3 : z.1 + 1 = 3 * m := by linarith only [hmax]
      rw [h3, mul_div_cancel_right₀ 3 hmp.ne']
      norm_num
  · obtain ⟨hz_tube, hside⟩ := hz
    have hm_eq : max (supNorm24 z.2) ((z.1 + 1) / 3) = 1 := by
      apply le_antisymm (hm_le_one z hz_tube)
      rcases hside with ht2 | hy1
      · have h1 : 1 ≤ (z.1 + 1) / 3 := by rw [ht2]; norm_num
        exact h1.trans (le_max_right (supNorm24 z.2) ((z.1 + 1) / 3))
      · exact hy1 ▸ le_max_left _ _
    unfold box3SideRetract
    dsimp only []
    rw [hm_eq, div_one, inv_one, one_smul]
    ext
    · dsimp; ring
    · rfl

/-- Zero elimination on a half-space tube `[0, 2] × [-1, 1]²⁴`: any continuous vector field `f`
with no zeros on the three interior sides `TubeHalf3Sides` is replaced by `f ∘ box3SideRetract`,
which agrees with `f` on `TubeHalf3Sides` and is nowhere zero on `TubeHalf25`. -/
theorem eliminate_zeros_on_half_tube {E : Type*} [TopologicalSpace E] [Zero E]
    {f : (ℝ × (Fin 24 → ℝ)) → E}
    (hf_cont : ContinuousOn f TubeHalf25)
    (hf_3sides : ∀ z ∈ TubeHalf3Sides, f z ≠ 0) :
    ∃ g : (ℝ × (Fin 24 → ℝ)) → E,
      ContinuousOn g TubeHalf25 ∧
      (∀ z ∈ TubeHalf3Sides, g z = f z) ∧
      (∀ z ∈ TubeHalf25, g z ≠ 0) := by
  obtain ⟨hr_cont, hr_mem, hr_id⟩ := box3SideRetract_spec
  refine ⟨f ∘ box3SideRetract,
    hf_cont.comp hr_cont (fun z hz => (hr_mem z hz).1),
    fun z hz => by dsimp [Function.comp]; rw [hr_id z hz],
    fun z hz => hf_3sides (box3SideRetract z) (hr_mem z hz)⟩

/-! ### Part IV: 25D Opposite-Sign Dipole Cancellation (`modelDipole25` & `cancelledDipole25`) -/

/-- Full interior 25-tube `[-2, 2] × [-1, 1]²⁴` surrounding a pair of opposite-sign B-zeros. -/
def TubeFull25 : Set (ℝ × (Fin 24 → ℝ)) :=
  {z | |z.1| ≤ 2 ∧ supNorm24 z.2 ≤ 1}

/-- Complete topological boundary `∂([-2, 2] × [-1, 1]²⁴)`. -/
def TubeFullBdry : Set (ℝ × (Fin 24 → ℝ)) :=
  {z | z ∈ TubeFull25 ∧ (|z.1| = 2 ∨ supNorm24 z.2 = 1)}

/-- Standard opposite-sign 25D dipole `(t² - 1, y)` with transverse zeros at `(±1, 0)` of
Jacobian determinants `±2`. -/
def modelDipole25 (z : ℝ × (Fin 24 → ℝ)) : ℝ × (Fin 24 → ℝ) :=
  (z.1 ^ 2 - 1, z.2)

theorem modelDipole25_zero_iff (z : ℝ × (Fin 24 → ℝ)) :
    modelDipole25 z = 0 ↔ (z = (-1, 0) ∨ z = (1, 0)) := by
  unfold modelDipole25
  rw [Prod.ext_iff]
  change (z.1 ^ 2 - 1 = 0 ∧ z.2 = 0) ↔ (z = (-1, 0) ∨ z = (1, 0))
  constructor
  · rintro ⟨ht, hy⟩
    have hfac : (z.1 + 1) * (z.1 - 1) = 0 := by linarith only [ht]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact Prod.ext (by linarith only [h1]) hy
    · right; exact Prod.ext (by linarith only [h2]) hy
  · rintro (rfl | rfl) <;> simp

/-- Explicit boundary-preserving nowhere-zero replacement on `[-2, 2] × [-1, 1]²⁴`:
`(t² - 1 + 2 (2 - |t|) (1 - ‖y‖_∞), y)`. -/
def cancelledDipole25 (z : ℝ × (Fin 24 → ℝ)) : ℝ × (Fin 24 → ℝ) :=
  (z.1 ^ 2 - 1 + 2 * (2 - |z.1|) * (1 - supNorm24 z.2), z.2)

theorem continuous_cancelledDipole25 : Continuous cancelledDipole25 := by
  unfold cancelledDipole25
  have h1 : Continuous (fun z : ℝ × (Fin 24 → ℝ) =>
      z.1 ^ 2 - 1 + 2 * (2 - |z.1|) * (1 - supNorm24 z.2)) :=
    ((continuous_fst.pow 2).sub continuous_const).add
      ((continuous_const.mul (continuous_const.sub (continuous_abs.comp continuous_fst))).mul
        (continuous_const.sub (continuous_supNorm24.comp continuous_snd)))
  exact h1.prodMk continuous_snd

theorem cancelledDipole25_eq_on_bdry {z : ℝ × (Fin 24 → ℝ)} (hz : z ∈ TubeFullBdry) :
    cancelledDipole25 z = modelDipole25 z := by
  unfold cancelledDipole25 modelDipole25
  rcases hz.2 with ht2 | hy1
  · rw [ht2]; simp
  · rw [hy1]; simp

theorem cancelledDipole25_ne_zero {z : ℝ × (Fin 24 → ℝ)} (_hz : z ∈ TubeFull25) :
    cancelledDipole25 z ≠ 0 := by
  intro h0
  unfold cancelledDipole25 at h0
  rw [Prod.ext_iff] at h0
  dsimp only [Prod.fst_zero, Prod.snd_zero] at h0
  obtain ⟨h1, hy0⟩ := h0
  have hsup0 : supNorm24 z.2 = 0 := (supNorm24_eq_zero_iff z.2).mpr hy0
  rw [hsup0] at h1
  have habs_sq : z.1 ^ 2 = |z.1| ^ 2 := (sq_abs z.1).symm
  rw [habs_sq] at h1
  have hpos : (|z.1| - 1) ^ 2 + 2 = 0 := by linarith only [h1]
  nlinarith only [hpos, sq_nonneg (|z.1| - 1)]

end
end MultiplicationBudget.DropUnion
