module

public import StructureCompetition.StableCore.SharpnessStepA
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Step B and Theorem 2 (Sharpness for Coverage, §2 of `STABLE-CORE.md`)

For every `d = n + 2 ≥ 2` and every `r ≥ 2`, constructs the closed connected wedge space
`sharpSpace n r ⊆ ℝ^d × AuxSpace d × ℝ^r` with proper surjective linear projection
`sharpProj n r : sharpSpace n r → ℝ^d`, and proves **Theorem 2 (sharpness for coverage)**
unconditionally:
- For every Glaeser refinement step `j < d`, there is a single connected component of
  `P_j = glaeserIter (sharpProj n r) j` whose closed output is all of `ℝ^d` (hence
  contains the unit sphere `S^{d-1}`).
- At step `d` (and equally for `stableCore` and `robustLocus`), on the unit sphere `S^{d-1}`:
  - for all `1 ≤ k < r`, the `k`-member menu error is strictly positive (`> 0`);
  - for `k = r`, the `r`-member menu error is `0`.
-/

@[expose] public section

namespace StructureCompetition

section AuxConvex

/-- Linear interpolation inside `AuxSpace n`. -/
def auxLerp : ∀ n : ℕ, ℝ → AuxSpace n → AuxSpace n → AuxSpace n
  | 0, _, _, _ => PUnit.unit
  | n + 1, t, (w₁, z₁), (w₂, z₂) => (auxLerp n t w₁ w₂, (1 - t) * z₁ + t * z₂)

lemma auxLerp_zero : ∀ (n : ℕ) (a b : AuxSpace n), auxLerp n 0 a b = a
  | 0, PUnit.unit, PUnit.unit => rfl
  | n + 1, (w₁, z₁), (w₂, z₂) => by
    simp [auxLerp, auxLerp_zero n w₁ w₂]

lemma auxLerp_one : ∀ (n : ℕ) (a b : AuxSpace n), auxLerp n 1 a b = b
  | 0, PUnit.unit, PUnit.unit => rfl
  | n + 1, (w₁, z₁), (w₂, z₂) => by
    simp [auxLerp, auxLerp_one n w₁ w₂]

lemma continuous_auxLerp : ∀ (n : ℕ) (a b : AuxSpace n), Continuous (fun t : ℝ => auxLerp n t a b)
  | 0, _, _ => continuous_const
  | n + 1, (w₁, _), (w₂, _) =>
    (continuous_auxLerp n w₁ w₂).prodMk
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))

lemma auxLerp_mem_auxCube : ∀ (n : ℕ) {t : ℝ} (_ : 0 ≤ t) (_ : t ≤ 1)
    {a b : AuxSpace n} (_ : a ∈ AuxCube n) (_ : b ∈ AuxCube n),
    auxLerp n t a b ∈ AuxCube n
  | 0, _, _, _, _, _, _, _ => Set.mem_univ _
  | n + 1, t, ht0, ht1, (w₁, z₁), (w₂, z₂), ha, hb =>
    ⟨auxLerp_mem_auxCube n ht0 ht1 ha.1 hb.1,
      ⟨by show (-1 : ℝ) ≤ (1 - t) * z₁ + t * z₂; nlinarith [ha.2.1, hb.2.1], by show (1 - t) * z₁ + t * z₂ ≤ 1; nlinarith [ha.2.2, hb.2.2]⟩⟩

end AuxConvex

section Sectors

/-- Sector boundary angle `k * π / (r - 1)` for `r ≥ 2`. -/
noncomputable def sectorAngle (r k : ℕ) : ℝ :=
  (k : ℝ) * Real.pi / ((r - 1 : ℕ) : ℝ)

/-- Closed sector cone `D_i ⊆ ℝ^{n+2}` for `i : Fin r` (`r ≥ 2`). -/
noncomputable def sectorCone (n r : ℕ) (i : Fin r) : Set (EuclideanSpace ℝ (Fin (n + 2))) :=
  if i.1 < r - 1 then
    { y | 0 ≤ lastCoord y ∧
          Real.sin (sectorAngle r i.1) * y 0 ≤ Real.cos (sectorAngle r i.1) * lastCoord y ∧
          Real.cos (sectorAngle r (i.1 + 1)) * lastCoord y ≤ Real.sin (sectorAngle r (i.1 + 1)) * y 0 }
  else
    { y | lastCoord y ≤ 0 }

/-- Open sector cone `int(D_i) ⊆ ℝ^{n+2}`. -/
noncomputable def openSector (n r : ℕ) (i : Fin r) : Set (EuclideanSpace ℝ (Fin (n + 2))) :=
  if i.1 < r - 1 then
    { y | 0 < lastCoord y ∧
          Real.sin (sectorAngle r i.1) * y 0 < Real.cos (sectorAngle r i.1) * lastCoord y ∧
          Real.cos (sectorAngle r (i.1 + 1)) * lastCoord y < Real.sin (sectorAngle r (i.1 + 1)) * y 0 }
  else
    { y | lastCoord y < 0 }

/-- Midpoint unit witness vector `v_i ∈ S^{n+1} ∩ openSector n r i`. -/
noncomputable def sectorWitness (n r : ℕ) (i : Fin r) : EuclideanSpace ℝ (Fin (n + 2)) :=
  if i.1 < r - 1 then
    WithLp.toLp 2 (fun k : Fin (n + 2) =>
      if k = 0 then Real.cos ((sectorAngle r i.1 + sectorAngle r (i.1 + 1)) / 2)
      else if k = Fin.last (n + 1) then Real.sin ((sectorAngle r i.1 + sectorAngle r (i.1 + 1)) / 2)
      else 0)
  else
    WithLp.toLp 2 (fun k : Fin (n + 2) => if k = Fin.last (n + 1) then (-1 : ℝ) else 0)

lemma zero_ne_last_succ (n : ℕ) : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
  intro h
  have := congrArg Fin.val h
  simp at this

lemma isClosed_sectorCone (n r : ℕ) (i : Fin r) : IsClosed (sectorCone n r i) := by
  unfold sectorCone
  split_ifs
  · have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin (n + 2)) => y 0) :=
      (EuclideanSpace.proj (0 : Fin (n + 2))).continuous
    exact (isClosed_le continuous_const continuous_lastCoord).inter
      ((isClosed_le (continuous_const.mul h0) (continuous_const.mul continuous_lastCoord)).inter
        (isClosed_le (continuous_const.mul continuous_lastCoord) (continuous_const.mul h0)))
  · exact isClosed_le continuous_lastCoord continuous_const

lemma isOpen_openSector (n r : ℕ) (i : Fin r) : IsOpen (openSector n r i) := by
  unfold openSector
  split_ifs
  · have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin (n + 2)) => y 0) :=
      (EuclideanSpace.proj (0 : Fin (n + 2))).continuous
    exact (isOpen_lt continuous_const continuous_lastCoord).inter
      ((isOpen_lt (continuous_const.mul h0) (continuous_const.mul continuous_lastCoord)).inter
        (isOpen_lt (continuous_const.mul continuous_lastCoord) (continuous_const.mul h0)))
  · exact isOpen_lt continuous_lastCoord continuous_const

lemma openSector_subset_sectorCone (n r : ℕ) (i : Fin r) :
    openSector n r i ⊆ sectorCone n r i := by
  unfold openSector sectorCone
  split_ifs
  · rintro y ⟨h1, h2, h3⟩
    exact ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩
  · intro y hy
    exact le_of_lt (show lastCoord y < 0 from hy)

lemma openSector_lastCoord_ne_zero (n r : ℕ) (i : Fin r)
    {y : EuclideanSpace ℝ (Fin (n + 2))} (hy : y ∈ openSector n r i) :
    lastCoord y ≠ 0 := by
  unfold openSector at hy
  split_ifs at hy
  · exact ne_of_gt hy.1
  · exact ne_of_lt hy

lemma sectorWitness_mem_sphere (n r : ℕ) (i : Fin r) :
    sectorWitness n r i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
  unfold sectorWitness
  split_ifs with hi
  · set μ := (sectorAngle r i.1 + sectorAngle r (i.1 + 1)) / 2
    have hsum : ∑ k : Fin (n + 2), ‖(WithLp.toLp 2 (fun k : Fin (n + 2) =>
        if k = 0 then Real.cos μ else if k = Fin.last (n + 1) then Real.sin μ else 0) :
        EuclideanSpace ℝ (Fin (n + 2))) k‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_castSucc]
      have hlast : ‖(if Fin.last (n + 1) = (0 : Fin (n + 2)) then Real.cos μ
          else if Fin.last (n + 1) = Fin.last (n + 1) then Real.sin μ else 0)‖ ^ 2 =
          Real.sin μ ^ 2 := by
        rw [ite_eq_right (zero_ne_last_succ n).symm, ite_eq_left rfl, Real.norm_eq_abs, sq_abs]
      have hinit : ∑ j : Fin (n + 1), ‖(if j.castSucc = (0 : Fin (n + 2)) then Real.cos μ
          else if j.castSucc = Fin.last (n + 1) then Real.sin μ else 0)‖ ^ 2 =
          Real.cos μ ^ 2 := by
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp [Real.norm_eq_abs, sq_abs]
        · intro b _ hb
          have h1 : b.castSucc ≠ (0 : Fin (n + 2)) := by
            intro h; apply hb; exact Fin.ext (by simpa using congrArg Fin.val h)
          have h2 : b.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last b
          simp [h1, h2]
        · intro h; exact absurd (Finset.mem_univ _) h
      change (∑ j : Fin (n + 1), ‖(if j.castSucc = (0 : Fin (n + 2)) then Real.cos μ
          else if j.castSucc = Fin.last (n + 1) then Real.sin μ else 0)‖ ^ 2) +
          ‖(if Fin.last (n + 1) = (0 : Fin (n + 2)) then Real.cos μ
          else if Fin.last (n + 1) = Fin.last (n + 1) then Real.sin μ else 0)‖ ^ 2 = 1
      rw [hinit, hlast, Real.cos_sq_add_sin_sq]
    rw [hsum, Real.sqrt_one]
  · have hsum : ∑ k : Fin (n + 2), ‖(WithLp.toLp 2 (fun k : Fin (n + 2) =>
        if k = Fin.last (n + 1) then (-1 : ℝ) else 0) :
        EuclideanSpace ℝ (Fin (n + 2))) k‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (Fin.last (n + 1))]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Real.sqrt_one]

lemma sectorWitness_mem_openSector (n : ℕ) {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    sectorWitness n r i ∈ openSector n r i := by
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < r - 1)
  unfold openSector sectorWitness
  split_ifs with hi
  · set θ₀ := sectorAngle r i.1
    set θ₁ := sectorAngle r (i.1 + 1)
    set μ := (θ₀ + θ₁) / 2
    have hμ_def : μ = (θ₀ + θ₁) / 2 := rfl
    have h0 : (WithLp.toLp 2 (fun k : Fin (n + 2) =>
        if k = 0 then Real.cos μ else if k = Fin.last (n + 1) then Real.sin μ else 0) :
        EuclideanSpace ℝ (Fin (n + 2))) 0 = Real.cos μ := by simp
    have hlast : lastCoord (WithLp.toLp 2 (fun k : Fin (n + 2) =>
        if k = 0 then Real.cos μ else if k = Fin.last (n + 1) then Real.sin μ else 0) :
        EuclideanSpace ℝ (Fin (n + 2))) = Real.sin μ := by
      unfold lastCoord
      change (if Fin.last (n + 1) = (0 : Fin (n + 2)) then Real.cos μ
        else if Fin.last (n + 1) = Fin.last (n + 1) then Real.sin μ else 0) = Real.sin μ
      rw [ite_eq_right (zero_ne_last_succ n).symm, ite_eq_left rfl]
    simp only [Set.mem_ofPred_eq, hlast]
    have hμ_pos : 0 < μ := by
      have : 0 < θ₁ := div_pos (mul_pos (by positivity) Real.pi_pos) hr1_pos
      have : 0 ≤ θ₀ := div_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) hr1_pos.le
      linarith [hμ_def]
    have hμ_lt : μ < Real.pi := by
      have h1 : θ₁ ≤ Real.pi := by
        unfold θ₁ sectorAngle
        rw [div_le_iff₀ hr1_pos]
        have hle : ((i.1 + 1 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i.1 + 1 ≤ r - 1)
        nlinarith [Real.pi_pos]
      have h0_lt : θ₀ < Real.pi := by
        unfold θ₀ sectorAngle
        rw [div_lt_iff₀ hr1_pos]
        have hlt : (i.1 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hi
        nlinarith [Real.pi_pos]
      linarith [hμ_def]
    have hdiff : μ - θ₀ = Real.pi / (2 * ((r - 1 : ℕ) : ℝ)) := by
      unfold μ θ₀ θ₁ sectorAngle; push_cast; ring
    have hdiff2 : θ₁ - μ = Real.pi / (2 * ((r - 1 : ℕ) : ℝ)) := by
      unfold μ θ₀ θ₁ sectorAngle; push_cast; ring
    have hhalf_pos : 0 < Real.pi / (2 * ((r - 1 : ℕ) : ℝ)) :=
      div_pos Real.pi_pos (by linarith)
    have hhalf_lt : Real.pi / (2 * ((r - 1 : ℕ) : ℝ)) < Real.pi := by
      rw [div_lt_iff₀ (by linarith)]
      have : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
      nlinarith [Real.pi_pos]
    refine ⟨Real.sin_pos_of_pos_of_lt_pi hμ_pos hμ_lt, ?_, ?_⟩
    · have hs : 0 < Real.sin (μ - θ₀) := by
        rw [hdiff]; exact Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt
      rw [Real.sin_sub] at hs
      change Real.sin θ₀ * Real.cos μ < Real.cos θ₀ * Real.sin μ
      linarith
    · have hs : 0 < Real.sin (θ₁ - μ) := by
        rw [hdiff2]; exact Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt
      rw [Real.sin_sub] at hs
      change Real.cos θ₁ * Real.sin μ < Real.sin θ₁ * Real.cos μ
      linarith
  · show lastCoord (WithLp.toLp 2 (fun k : Fin (n + 2) =>
        if k = Fin.last (n + 1) then (-1 : ℝ) else 0) : EuclideanSpace ℝ (Fin (n + 2))) < 0
    unfold lastCoord
    change (if Fin.last (n + 1) = Fin.last (n + 1) then (-1 : ℝ) else 0) < 0
    norm_num

lemma sectorWitness_not_mem_sectorCone_of_ne (n : ℕ) {r : ℕ} (hr : 2 ≤ r) {i j : Fin r}
    (hne : j ≠ i) :
    sectorWitness n r i ∉ sectorCone n r j := by
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < r - 1)
  have hvi_open : sectorWitness n r i ∈ openSector n r i := sectorWitness_mem_openSector n hr i
  unfold sectorCone
  split_ifs with hj
  · by_cases hi : i.1 < r - 1
    · have hval_ne : j.1 ≠ i.1 := fun h => hne (Fin.ext h)
      set μ := (sectorAngle r i.1 + sectorAngle r (i.1 + 1)) / 2
      have h0 : sectorWitness n r i 0 = Real.cos μ := by
        unfold sectorWitness; rw [ite_eq_left hi]; simp [μ]
      have hlast : lastCoord (sectorWitness n r i) = Real.sin μ := by
        unfold sectorWitness lastCoord; rw [ite_eq_left hi]
        change (if Fin.last (n + 1) = (0 : Fin (n + 2)) then Real.cos μ
          else if Fin.last (n + 1) = Fin.last (n + 1) then Real.sin μ else 0) = Real.sin μ
        rw [ite_eq_right (zero_ne_last_succ n).symm, ite_eq_left rfl]
      rintro ⟨-, hle1, hle2⟩
      rw [h0, hlast] at hle1 hle2
      rcases lt_or_gt_of_ne hval_ne with hjlt | hilt
      · have hpos : 0 < μ - sectorAngle r (j.1 + 1) := by
          have hle : ((j.1 + 1 : ℕ) : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast (by omega : j.1 + 1 ≤ i.1)
          have hle' : sectorAngle r (j.1 + 1) ≤ sectorAngle r i.1 := by
            unfold sectorAngle
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle Real.pi_pos.le) hr1_pos.le
          have hstep : sectorAngle r i.1 < sectorAngle r (i.1 + 1) := by
            unfold sectorAngle
            apply div_lt_div_of_pos_right _ hr1_pos
            apply mul_lt_mul_of_pos_right _ Real.pi_pos
            exact_mod_cast Nat.lt_succ_self i.1
          linarith [show μ = (sectorAngle r i.1 + sectorAngle r (i.1 + 1)) / 2 from rfl]
        have hlt_pi : μ - sectorAngle r (j.1 + 1) < Real.pi := by
          have hμ_lt : μ < Real.pi := by
            have h1 : ((i.1 + 1 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i.1 + 1 ≤ r - 1)
            have h0' : (i.1 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hi
            have ha : sectorAngle r i.1 < Real.pi := (div_lt_iff₀ hr1_pos).mpr (by nlinarith [Real.pi_pos])
            have hb : sectorAngle r (i.1 + 1) ≤ Real.pi := (div_le_iff₀ hr1_pos).mpr (by nlinarith [Real.pi_pos])
            linarith [show μ = (sectorAngle r i.1 + sectorAngle r (i.1 + 1)) / 2 from rfl]
          have hnonneg : 0 ≤ sectorAngle r (j.1 + 1) :=
            div_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) hr1_pos.le
          linarith
        have hsin : 0 < Real.sin (μ - sectorAngle r (j.1 + 1)) :=
          Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi
        rw [Real.sin_sub] at hsin
        linarith
      · have hpos : 0 < sectorAngle r j.1 - μ := by
          have hle : ((i.1 + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast (by omega : i.1 + 1 ≤ j.1)
          have hle' : sectorAngle r (i.1 + 1) ≤ sectorAngle r j.1 := by
            unfold sectorAngle
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle Real.pi_pos.le) hr1_pos.le
          have hstep : sectorAngle r i.1 < sectorAngle r (i.1 + 1) := by
            unfold sectorAngle
            apply div_lt_div_of_pos_right _ hr1_pos
            apply mul_lt_mul_of_pos_right _ Real.pi_pos
            exact_mod_cast Nat.lt_succ_self i.1
          linarith [show μ = (sectorAngle r i.1 + sectorAngle r (i.1 + 1)) / 2 from rfl]
        have hlt_pi : sectorAngle r j.1 - μ < Real.pi := by
          have hj_lt : sectorAngle r j.1 < Real.pi := by
            unfold sectorAngle
            rw [div_lt_iff₀ hr1_pos]
            have : (j.1 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hj
            nlinarith [Real.pi_pos]
          have hμ_nonneg : 0 ≤ μ := by
            have h1 : 0 ≤ sectorAngle r i.1 := div_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) hr1_pos.le
            have h2 : 0 ≤ sectorAngle r (i.1 + 1) := div_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) hr1_pos.le
            linarith [show μ = (sectorAngle r i.1 + sectorAngle r (i.1 + 1)) / 2 from rfl]
          linarith
        have hsin : 0 < Real.sin (sectorAngle r j.1 - μ) :=
          Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi
        rw [Real.sin_sub] at hsin
        linarith
    · rintro ⟨hge, -⟩
      unfold openSector at hvi_open
      rw [ite_eq_right hi] at hvi_open
      have : lastCoord (sectorWitness n r i) < 0 := hvi_open
      linarith
  · have hi : i.1 < r - 1 := by
      have : j.1 = r - 1 := by omega
      have : i.1 ≠ r - 1 := fun h => hne (Fin.ext (by omega))
      omega
    intro hle
    have hle' : lastCoord (sectorWitness n r i) ≤ 0 := hle
    unfold openSector at hvi_open
    rw [ite_eq_left hi] at hvi_open
    have : 0 < lastCoord (sectorWitness n r i) := hvi_open.1
    linarith

lemma convex_openSector (n r : ℕ) (i : Fin r) : Convex ℝ (openSector n r i) := by
  intro x hx y hy a b ha hb hab
  unfold openSector at hx hy ⊢
  split_ifs at hx hy ⊢
  · have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
    have hlast : lastCoord (a • x + b • y) = a * lastCoord x + b * lastCoord y := by
      simp [lastCoord]
    simp only [Set.mem_ofPred_eq, h0, hlast]
    refine ⟨?_, ?_, ?_⟩
    · by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy.1
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [hx.1, hy.1]
    · by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy.2.1
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [hx.2.1, hy.2.1]
    · by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy.2.2
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [hx.2.2, hy.2.2]
  · have hlast : lastCoord (a • x + b • y) = a * lastCoord x + b * lastCoord y := by
      simp [lastCoord]
    show lastCoord (a • x + b • y) < 0
    rw [hlast]
    have hx' : lastCoord x < 0 := hx
    have hy' : lastCoord y < 0 := hy
    by_cases ha0 : a = 0
    · subst ha0; have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith

lemma isConnected_openSector (n : ℕ) {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    IsConnected (openSector n r i) :=
  (convex_openSector n r i).isConnected ⟨sectorWitness n r i, sectorWitness_mem_openSector n hr i⟩

lemma closure_openSector_eq (n : ℕ) {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    closure (openSector n r i) = sectorCone n r i := by
  apply Set.Subset.antisymm
  · exact closure_minimal (openSector_subset_sectorCone n r i) (isClosed_sectorCone n r i)
  · intro y hy
    rw [Metric.mem_closure_iff]
    intro ε hε
    let v := sectorWitness n r i
    have hv_open : v ∈ openSector n r i := sectorWitness_mem_openSector n hr i
    have hv_norm : ‖v‖ = 1 := by
      have := sectorWitness_mem_sphere n r i
      rwa [Metric.mem_sphere, dist_zero_right] at this
    refine ⟨y + (ε / 2) • v, ?_, ?_⟩
    · have h0 : (y + (ε / 2) • v) 0 = y 0 + (ε / 2) * v 0 := by simp
      have hlast : lastCoord (y + (ε / 2) • v) = lastCoord y + (ε / 2) * lastCoord v := by
        simp [lastCoord]
      unfold openSector at hv_open ⊢
      unfold sectorCone at hy
      split_ifs at hy hv_open ⊢
      · simp only [Set.mem_ofPred_eq, h0, hlast]
        refine ⟨by nlinarith [hy.1, hv_open.1], by nlinarith [hy.2.1, hv_open.2.1],
          by nlinarith [hy.2.2, hv_open.2.2]⟩
      · show lastCoord (y + (ε / 2) • v) < 0
        rw [hlast]
        have hy' : lastCoord y ≤ 0 := hy
        have hv' : lastCoord v < 0 := hv_open
        nlinarith
    · rw [dist_eq_norm, show y - (y + (ε / 2) • v) = -((ε / 2) • v) by abel,
        norm_neg, norm_smul, hv_norm, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε

/-- The `r` closed sectors cover all of `ℝ^{n+2}`. -/
theorem iUnion_sectorCone_eq_univ (n : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    (⋃ i : Fin r, sectorCone n r i) = Set.univ := by
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro y _
  rw [Set.mem_iUnion]
  by_cases hu : lastCoord y ≤ 0
  · refine ⟨⟨r - 1, by omega⟩, ?_⟩
    unfold sectorCone
    rw [ite_eq_right (by omega : ¬ (r - 1 < r - 1))]
    exact hu
  · push Not at hu
    have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
    set ρ := Real.sqrt (y 0 ^ 2 + lastCoord y ^ 2)
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
    set c := y 0 / ρ
    set s := lastCoord y / ρ
    have hc2_s2 : c ^ 2 + s ^ 2 = 1 := by
      unfold c s
      rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
      exact (Real.sq_sqrt (by positivity)).symm
    have hc_le : |c| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg s]
    have hs_pos : 0 < s := div_pos hu hρ_pos
    set φ := Real.arccos c
    have hcos : Real.cos φ = c := Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
    have hsin : Real.sin φ = s := by
      rw [Real.sin_arccos]
      have h1 : 1 - c ^ 2 = s ^ 2 := by linarith
      rw [h1, Real.sqrt_sq hs_pos.le]
    have hφ_nonneg : 0 ≤ φ := Real.arccos_nonneg c
    have hφ_le_pi : φ ≤ Real.pi := Real.arccos_le_pi c
    let k := min (r - 2) ⌊φ * ((r - 1 : ℕ) : ℝ) / Real.pi⌋₊
    have hk_lt : k < r - 1 := lt_of_le_of_lt (min_le_left _ _) (by omega)
    refine ⟨⟨k, by omega⟩, ?_⟩
    unfold sectorCone
    rw [ite_eq_left hk_lt]
    have hθ0_le : sectorAngle r k ≤ φ := by
      unfold sectorAngle
      rw [div_le_iff₀ hr1_pos]
      have hle_fl : (k : ℝ) ≤ φ * ((r - 1 : ℕ) : ℝ) / Real.pi := by
        have hk_le : k ≤ ⌊φ * ((r - 1 : ℕ) : ℝ) / Real.pi⌋₊ := min_le_right _ _
        exact le_trans (by exact_mod_cast hk_le) (Nat.floor_le (by positivity))
      calc (k : ℝ) * Real.pi
          ≤ (φ * ((r - 1 : ℕ) : ℝ) / Real.pi) * Real.pi := mul_le_mul_of_nonneg_right hle_fl Real.pi_pos.le
        _ = φ * ((r - 1 : ℕ) : ℝ) := div_mul_cancel₀ _ Real.pi_ne_zero
    have hφ_le_θ1 : φ ≤ sectorAngle r (k + 1) := by
      unfold sectorAngle
      rw [le_div_iff₀ hr1_pos]
      by_cases hmin : r - 2 ≤ ⌊φ * ((r - 1 : ℕ) : ℝ) / Real.pi⌋₊
      · have hk_eq : k = r - 2 := min_eq_left hmin
        have hk1 : k + 1 = r - 1 := by omega
        rw [hk1]
        nlinarith [Real.pi_pos]
      · have hk_eq : k = ⌊φ * ((r - 1 : ℕ) : ℝ) / Real.pi⌋₊ := min_eq_right (le_of_not_ge hmin)
        have hlt : φ * ((r - 1 : ℕ) : ℝ) / Real.pi < ((k + 1 : ℕ) : ℝ) := by
          rw [hk_eq]; exact_mod_cast Nat.lt_floor_add_one _
        have hmul := mul_lt_mul_of_pos_right hlt Real.pi_pos
        rw [div_mul_cancel₀ _ Real.pi_ne_zero] at hmul
        exact hmul.le
    have hθ0_nonneg : 0 ≤ sectorAngle r k :=
      div_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) hr1_pos.le
    have hθ1_le_pi : sectorAngle r (k + 1) ≤ Real.pi := by
      unfold sectorAngle
      rw [div_le_iff₀ hr1_pos]
      have : ((k + 1 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ r - 1)
      nlinarith [Real.pi_pos]
    have hsin1 : 0 ≤ Real.sin (φ - sectorAngle r k) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsin2 : 0 ≤ Real.sin (sectorAngle r (k + 1) - φ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub, hsin, hcos] at hsin1 hsin2
    have hy0 : y 0 = ρ * c := by unfold c; field_simp
    have hyl : lastCoord y = ρ * s := by unfold s; field_simp
    refine ⟨hu.le, ?_, ?_⟩
    · rw [hy0, hyl]
      have : Real.cos (sectorAngle r k) * (ρ * s) - Real.sin (sectorAngle r k) * (ρ * c) =
          ρ * (s * Real.cos (sectorAngle r k) - c * Real.sin (sectorAngle r k)) := by ring
      nlinarith [mul_nonneg hρ_pos.le hsin1]
    · rw [hy0, hyl]
      have : Real.sin (sectorAngle r (k + 1)) * (ρ * c) - Real.cos (sectorAngle r (k + 1)) * (ρ * s) =
          ρ * (Real.sin (sectorAngle r (k + 1)) * c - Real.cos (sectorAngle r (k + 1)) * s) := by ring
      nlinarith [mul_nonneg hρ_pos.le hsin2]

/-- Base region `F_i = D_i ∪ closedBall 0 (1/3)` for copy `i`. -/
noncomputable def sectorBase (n r : ℕ) (i : Fin r) : Set (EuclideanSpace ℝ (Fin (n + 2))) :=
  sectorCone n r i ∪ Metric.closedBall 0 (1 / 3 : ℝ)

lemma isClosed_sectorBase (n r : ℕ) (i : Fin r) : IsClosed (sectorBase n r i) :=
  (isClosed_sectorCone n r i).union Metric.isClosed_closedBall

lemma ball_subset_sectorBase (n r : ℕ) (i : Fin r) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 2))) (1 / 3 : ℝ) ⊆ sectorBase n r i :=
  Metric.ball_subset_closedBall.trans Set.subset_union_right

lemma sectorBase_smul_mem (n r : ℕ) (i : Fin r) {y : EuclideanSpace ℝ (Fin (n + 2))}
    (hy : y ∈ sectorBase n r i) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • y ∈ sectorBase n r i := by
  rcases hy with hcone | hball
  · left
    unfold sectorCone at hcone ⊢
    split_ifs at hcone ⊢
    · have h0 : (t • y) 0 = t * y 0 := by simp
      have hlast : lastCoord (t • y) = t * lastCoord y := by simp [lastCoord]
      simp only [Set.mem_ofPred_eq, h0, hlast]
      refine ⟨mul_nonneg ht0 hcone.1, by nlinarith [hcone.2.1], by nlinarith [hcone.2.2]⟩
    · show lastCoord (t • y) ≤ 0
      have hlast : lastCoord (t • y) = t * lastCoord y := by simp [lastCoord]
      rw [hlast]
      exact mul_nonpos_of_nonneg_of_nonpos ht0 hcone
  · right
    rw [Metric.mem_closedBall, dist_zero_right] at hball ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    nlinarith [norm_nonneg y]

lemma sectorWitness_not_mem_sectorBase_of_ne (n : ℕ) {r : ℕ} (hr : 2 ≤ r) {i j : Fin r}
    (hne : j ≠ i) :
    sectorWitness n r i ∉ sectorBase n r j := by
  rintro (hcone | hball)
  · exact sectorWitness_not_mem_sectorCone_of_ne n hr hne hcone
  · have hs := sectorWitness_mem_sphere n r i
    rw [Metric.mem_sphere] at hs
    rw [Metric.mem_closedBall] at hball
    linarith

end Sectors

section SharpSpace

/-- Ambient type for the Step B wedge space: `ℝ^{n+2} × AuxSpace (n + 2) × (Fin r → ℝ)`. -/
abbrev SharpAmbient (n r : ℕ) :=
  EuclideanSpace ℝ (Fin (n + 2)) × AuxSpace (n + 2) × (Fin r → ℝ)

/-- Closed embedding of copy `i` into `SharpAmbient n r`:
`s ↦ (s.1, s.2, dist s p_d • e_i)`. -/
noncomputable def sharpEmbed (n r : ℕ) (i : Fin r)
    (s : EuclideanSpace ℝ (Fin (n + 2)) × AuxSpace (n + 2)) : SharpAmbient n r :=
  (s.1, s.2, dist s (stepAMark (n + 1)) • Pi.single i (1 : ℝ))

lemma sharpEmbed_fst {n r : ℕ} {i : Fin r}
    {s : EuclideanSpace ℝ (Fin (n + 2)) × AuxSpace (n + 2)}
    {x : SharpAmbient n r} (h : sharpEmbed n r i s = x) :
    x.1 = s.1 ∧ x.2.1 = s.2 := by
  rw [← h]; exact ⟨rfl, rfl⟩

lemma sharpEmbed_pair {n r : ℕ} {i : Fin r}
    {s : EuclideanSpace ℝ (Fin (n + 2)) × AuxSpace (n + 2)}
    {x : SharpAmbient n r} (h : sharpEmbed n r i s = x) :
    (x.1, x.2.1) = s := by
  rw [← h]; rfl

lemma continuous_sharpEmbed (n r : ℕ) (i : Fin r) : Continuous (sharpEmbed n r i) :=
  continuous_fst.prodMk
    (continuous_snd.prodMk ((continuous_id.dist continuous_const).smul continuous_const))

/-- Copy `i` inside `SharpAmbient n r`. -/
noncomputable def sharpCopy (n r : ℕ) (i : Fin r) : Set (SharpAmbient n r) :=
  sharpEmbed n r i '' { s ∈ stepASet (n + 1) | s.1 ∈ sectorBase n r i }

/-- The Step B wedge space `E_{n+2, r} = ⋃_i sharpCopy n r i`. -/
noncomputable def sharpSpace (n r : ℕ) : Set (SharpAmbient n r) :=
  ⋃ i : Fin r, sharpCopy n r i

/-- The identified marked point `\bar p_d = (0, auxZero d, 0) ∈ sharpSpace n r`. -/
def sharpMark (n r : ℕ) : SharpAmbient n r :=
  ((stepAMark (n + 1)).1, (stepAMark (n + 1)).2, 0)

/-- The linear projection `π : E_{n+2, r} → ℝ^{n+2}` onto the first factor. -/
def sharpProj (n r : ℕ) (x : sharpSpace n r) : EuclideanSpace ℝ (Fin (n + 2)) :=
  x.1.1

lemma continuous_sharpProj (n r : ℕ) : Continuous (sharpProj n r) :=
  continuous_fst.comp continuous_subtypeVal

lemma sharpEmbed_mark (n r : ℕ) (i : Fin r) :
    sharpEmbed n r i (stepAMark (n + 1)) = sharpMark n r := by
  simp [sharpEmbed, sharpMark]

lemma sharpMark_mem_copy (n r : ℕ) (i : Fin r) :
    sharpMark n r ∈ sharpCopy n r i := by
  refine ⟨stepAMark (n + 1), ⟨stepAMark_mem (n + 1), ?_⟩, sharpEmbed_mark n r i⟩
  right
  simp [stepAMark]

lemma sharpMark_mem_sharpSpace (n : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    sharpMark n r ∈ sharpSpace n r :=
  Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, sharpMark_mem_copy n r ⟨0, by omega⟩⟩

lemma isClosed_sharpCopy (n r : ℕ) (i : Fin r) : IsClosed (sharpCopy n r i) := by
  have hA_closed : IsClosed ({ s : EuclideanSpace ℝ (Fin (n + 2)) × AuxSpace (n + 2) |
      s ∈ stepASet (n + 1) ∧ s.1 ∈ sectorBase n r i }) :=
    (isClosed_stepASet (n + 1)).inter ((isClosed_sectorBase n r i).preimage continuous_fst)
  have hEq : sharpCopy n r i =
      { x : SharpAmbient n r |
        (x.1, x.2.1) ∈ { s ∈ stepASet (n + 1) | s.1 ∈ sectorBase n r i } ∧
        x.2.2 = dist (x.1, x.2.1) (stepAMark (n + 1)) • Pi.single i (1 : ℝ) } := by
    ext ⟨y, a, v⟩
    simp only [sharpCopy, Set.mem_image, sharpEmbed, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨y', a'⟩, hmem, hEq⟩
      cases hEq
      exact ⟨hmem, rfl⟩
    · rintro ⟨hmem, rfl⟩
      exact ⟨(y, a), hmem, rfl⟩
  rw [hEq]
  have hproj : Continuous (fun x : SharpAmbient n r => (x.1, x.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  exact (hA_closed.preimage hproj).inter
    (isClosed_eq (continuous_snd.comp continuous_snd)
      ((hproj.dist continuous_const).smul continuous_const))

theorem isClosed_sharpSpace (n r : ℕ) : IsClosed (sharpSpace n r) :=
  isClosed_iUnion_of_finite (isClosed_sharpCopy n r)

theorem surjective_sharpProj (n : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    Function.Surjective (sharpProj n r) := by
  intro y
  have hy_mem : y ∈ ⋃ i : Fin r, sectorCone n r i := by
    rw [iUnion_sectorCone_eq_univ n hr]; trivial
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy_mem
  obtain ⟨⟨s, hs⟩, hs_eq⟩ := surjective_stepAProj (n + 1) y
  have hs1 : s.1 = y := hs_eq
  have hx : sharpEmbed n r i s ∈ sharpSpace n r :=
    Set.mem_iUnion.mpr ⟨i, s, ⟨hs, hs1 ▸ Or.inl hi⟩, rfl⟩
  exact ⟨⟨sharpEmbed n r i s, hx⟩, hs1⟩

theorem isProperMap_sharpProj (n r : ℕ) : IsProperMap (sharpProj n r) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_sharpProj n r, fun K hK => ?_⟩
  have himg : Subtype.val '' (sharpProj n r ⁻¹' K) =
      ⋃ i : Fin r, sharpEmbed n r i ''
        (Subtype.val '' (stepAProj (n + 1) ⁻¹' (K ∩ sectorBase n r i))) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_iUnion, sharpProj]
    constructor
    · rintro ⟨⟨x', hx'⟩, hx'K, rfl⟩
      obtain ⟨i, s, ⟨hs, hsF⟩, rfl⟩ := Set.mem_iUnion.mp hx'
      exact ⟨i, s, ⟨⟨s, hs⟩, ⟨hx'K, hsF⟩, rfl⟩, rfl⟩
    · rintro ⟨i, s, ⟨⟨s', hs'⟩, ⟨hs'K, hs'F⟩, rfl⟩, rfl⟩
      have hx_mem : sharpEmbed n r i s' ∈ sharpSpace n r :=
        Set.mem_iUnion.mpr ⟨i, s', ⟨hs', hs'F⟩, rfl⟩
      exact ⟨⟨sharpEmbed n r i s', hx_mem⟩, hs'K, rfl⟩
  have hcomp_img : IsCompact (Subtype.val '' (sharpProj n r ⁻¹' K)) := by
    rw [himg]
    refine isCompact_iUnion fun i => ?_
    have hK_i : IsCompact (K ∩ sectorBase n r i) :=
      hK.inter_right (isClosed_sectorBase n r i)
    have hpre : IsCompact (stepAProj (n + 1) ⁻¹' (K ∩ sectorBase n r i)) :=
      (isProperMap_stepAProj (n + 1)).isCompact_preimage hK_i
    exact (hpre.image continuous_subtypeVal).image (continuous_sharpEmbed n r i)
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hcomp_img

/-- Each copy `sharpCopy n r i` is path-connected to `sharpMark n r`, hence
`sharpSpace n r` is connected. -/
theorem isConnected_sharpSpace (n : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    IsConnected (sharpSpace n r) := by
  have hpc : IsPathConnected (sharpSpace n r) := by
    refine ⟨sharpMark n r, sharpMark_mem_sharpSpace n hr, fun x hx => ?_⟩
    obtain ⟨i, ⟨y, ⟨w, z⟩⟩, ⟨hs, hyF⟩, rfl⟩ := Set.mem_iUnion.mp hx
    suffices hjoin : JoinedIn { s ∈ stepASet (n + 1) | s.1 ∈ sectorBase n r i }
        (stepAMark (n + 1)) (y, (w, z)) by
      have hcopy : JoinedIn (sharpCopy n r i) (sharpMark n r) (sharpEmbed n r i (y, (w, z))) := by
        rw [← sharpEmbed_mark n r i]
        exact hjoin.map (continuous_sharpEmbed n r i).continuousOn
      exact hcopy.mono (Set.subset_iUnion (sharpCopy n r) i)
    have h0_mem : (0 : EuclideanSpace ℝ (Fin (n + 2))) ∈ sectorBase n r i := by
      right; simp
    have hinit0 : initVec (0 : EuclideanSpace ℝ (Fin (n + 2))) = 0 := by ext k; simp [initVec]
    have hlast0 : lastCoord (0 : EuclideanSpace ℝ (Fin (n + 2))) = 0 := by simp [lastCoord]
    have hh0_zero : stepAHeight n (0, auxZero (n + 1)) = 0 := by
      rw [stepAHeight_eq_zero_iff]
      exact stepAMark_mem n
    rcases hs.2 with ⟨hu_ge, hz_eq⟩ | ⟨hu_le, hz_eq⟩
    · have hz_eq' : z = stepAHeight n (initVec y, w) := hz_eq
      have h1 : JoinedIn { s ∈ stepASet (n + 1) | s.1 ∈ sectorBase n r i }
          (stepAMark (n + 1)) (0, (w, stepAHeight n (0, w))) := by
        refine ⟨{
          toFun := fun t => (0, (auxLerp (n + 1) (t : ℝ) (auxZero (n + 1)) w,
            stepAHeight n (0, auxLerp (n + 1) (t : ℝ) (auxZero (n + 1)) w)))
          continuous_toFun := continuous_const.prodMk
            (((continuous_auxLerp (n + 1) (auxZero (n + 1)) w).comp continuous_subtypeVal).prodMk
              ((continuous_stepAHeight n).comp (continuous_const.prodMk
                ((continuous_auxLerp (n + 1) (auxZero (n + 1)) w).comp continuous_subtypeVal))))
          source' := by
            change (0, (auxLerp (n + 1) 0 (auxZero (n + 1)) w,
              stepAHeight n (0, auxLerp (n + 1) 0 (auxZero (n + 1)) w))) = (0, (auxZero (n + 1), 0))
            rw [auxLerp_zero, hh0_zero]
          target' := by
            change (0, (auxLerp (n + 1) 1 (auxZero (n + 1)) w,
              stepAHeight n (0, auxLerp (n + 1) 1 (auxZero (n + 1)) w))) = (0, (w, stepAHeight n (0, w)))
            rw [auxLerp_one]
        }, fun t => ⟨⟨auxLerp_mem_auxCube (n + 1) t.2.1 t.2.2 (auxZero_mem_auxCube (n + 1)) hs.1,
          Or.inl ⟨by show 0 ≤ lastCoord (0 : EuclideanSpace ℝ (Fin (n + 2))); rw [hlast0], by show stepAHeight n (0, _) = stepAHeight n (initVec 0, _); rw [hinit0]; rfl⟩⟩, h0_mem⟩⟩
      have h2 : JoinedIn { s ∈ stepASet (n + 1) | s.1 ∈ sectorBase n r i }
          (0, (w, stepAHeight n (0, w))) (y, (w, z)) := by
        refine ⟨{
          toFun := fun t => ((t : ℝ) • y, (w, stepAHeight n (initVec ((t : ℝ) • y), w)))
          continuous_toFun := (continuous_subtypeVal.smul continuous_const).prodMk
            (continuous_const.prodMk
              ((continuous_stepAHeight n).comp
                ((continuous_initVec.comp (continuous_subtypeVal.smul continuous_const)).prodMk
                  continuous_const)))
          source' := by simp [hinit0]
          target' := by simp [hz_eq']
        }, fun t => ⟨⟨hs.1, Or.inl ⟨by
          show 0 ≤ lastCoord ((t : ℝ) • y)
          have : lastCoord ((t : ℝ) • y) = (t : ℝ) * lastCoord y := by simp [lastCoord]
          rw [this]; exact mul_nonneg t.2.1 hu_ge, rfl⟩⟩,
          sectorBase_smul_mem n r i hyF t.2.1 t.2.2⟩⟩
      exact h1.trans h2
    · have hz_eq' : z = -stepAHeight n (initVec y, w) := hz_eq
      have h1 : JoinedIn { s ∈ stepASet (n + 1) | s.1 ∈ sectorBase n r i }
          (stepAMark (n + 1)) (0, (w, -stepAHeight n (0, w))) := by
        refine ⟨{
          toFun := fun t => (0, (auxLerp (n + 1) (t : ℝ) (auxZero (n + 1)) w,
            -stepAHeight n (0, auxLerp (n + 1) (t : ℝ) (auxZero (n + 1)) w)))
          continuous_toFun := continuous_const.prodMk
            (((continuous_auxLerp (n + 1) (auxZero (n + 1)) w).comp continuous_subtypeVal).prodMk
              ((continuous_stepAHeight n).comp (continuous_const.prodMk
                ((continuous_auxLerp (n + 1) (auxZero (n + 1)) w).comp continuous_subtypeVal))).neg)
          source' := by
            change (0, (auxLerp (n + 1) 0 (auxZero (n + 1)) w,
              -stepAHeight n (0, auxLerp (n + 1) 0 (auxZero (n + 1)) w))) = (0, (auxZero (n + 1), 0))
            rw [auxLerp_zero, hh0_zero, neg_zero]
          target' := by
            change (0, (auxLerp (n + 1) 1 (auxZero (n + 1)) w,
              -stepAHeight n (0, auxLerp (n + 1) 1 (auxZero (n + 1)) w))) = (0, (w, -stepAHeight n (0, w)))
            rw [auxLerp_one]
        }, fun t => ⟨⟨auxLerp_mem_auxCube (n + 1) t.2.1 t.2.2 (auxZero_mem_auxCube (n + 1)) hs.1,
          Or.inr ⟨by show lastCoord (0 : EuclideanSpace ℝ (Fin (n + 2))) ≤ 0; rw [hlast0], by show -stepAHeight n (0, _) = -stepAHeight n (initVec 0, _); rw [hinit0]; rfl⟩⟩, h0_mem⟩⟩
      have h2 : JoinedIn { s ∈ stepASet (n + 1) | s.1 ∈ sectorBase n r i }
          (0, (w, -stepAHeight n (0, w))) (y, (w, z)) := by
        refine ⟨{
          toFun := fun t => ((t : ℝ) • y, (w, -stepAHeight n (initVec ((t : ℝ) • y), w)))
          continuous_toFun := (continuous_subtypeVal.smul continuous_const).prodMk
            (continuous_const.prodMk
              (((continuous_stepAHeight n).comp
                ((continuous_initVec.comp (continuous_subtypeVal.smul continuous_const)).prodMk
                  continuous_const))).neg)
          source' := by simp [hinit0]
          target' := by simp [hz_eq']
        }, fun t => ⟨⟨hs.1, Or.inr ⟨by
          show lastCoord ((t : ℝ) • y) ≤ 0
          have : lastCoord ((t : ℝ) • y) = (t : ℝ) * lastCoord y := by simp [lastCoord]
          rw [this]; exact mul_nonpos_of_nonneg_of_nonpos t.2.1 hu_le, rfl⟩⟩,
          sectorBase_smul_mem n r i hyF t.2.1 t.2.2⟩⟩
      exact h1.trans h2
  exact hpc.isConnected

/-- Every point of `sharpSpace n r` has its first two coordinates in `stepASet (n + 1)`. -/
lemma sharpSpace_mem_stepASet {n r : ℕ} (x : sharpSpace n r) :
    (x.1.1, x.1.2.1) ∈ stepASet (n + 1) := by
  obtain ⟨i, s, ⟨hs, -⟩, hEq⟩ := Set.mem_iUnion.mp x.2
  rw [sharpEmbed_pair hEq]
  exact hs

/-- Localization of Glaeser iterates over the open ball `B(0, 1/3)`:
for every `j : ℕ` and every `x ∈ sharpSpace n r` with `sharpProj n r x ∈ B(0, 1/3)`,
`x ∈ P_j(sharpProj n r)` iff `(x.1.1, x.1.2.1) ∈ P_j(stepAProj (n + 1))`! -/
theorem sharp_glaeserIter_ball (n : ℕ) {r : ℕ} (hr : 2 ≤ r) (j : ℕ) :
    ∀ x : sharpSpace n r, sharpProj n r x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 2))) (1 / 3 : ℝ) →
      (x ∈ glaeserIter (sharpProj n r) j ↔
        (⟨(x.1.1, x.1.2.1), sharpSpace_mem_stepASet x⟩ : stepASet (n + 1)) ∈
          glaeserIter (stepAProj (n + 1)) j) := by
  have hrange : closure (Set.range (sharpProj n r)) = Set.univ := by
    rw [(surjective_sharpProj n hr).range_eq, closure_univ]
  have hrangeA : closure (Set.range (stepAProj (n + 1))) = Set.univ := by
    rw [range_stepAProj (n + 1), closure_univ]
  have hball_open : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 2))) (1 / 3 : ℝ)) :=
    Metric.isOpen_ball
  induction j with
  | zero =>
    intro _ _; simp
  | succ k ih =>
    intro x hx_ball
    rw [glaeserIter_succ, mem_glaeserStep_iff, glaeserIter_succ, mem_glaeserStep_iff]
    rw [hrange, hrangeA, nhdsWithin_univ, nhdsWithin_univ]
    refine and_congr (ih x hx_ball) ?_
    let s₀ : stepASet (n + 1) := ⟨(x.1.1, x.1.2.1), sharpSpace_mem_stepASet x⟩
    by_cases hmark : (x.1.1, x.1.2.1) = stepAMark (n + 1)
    · have hx_eq : x.1 = sharpMark n r := by
        obtain ⟨i, s, ⟨-, -⟩, hEq⟩ := Set.mem_iUnion.mp x.2
        have hs_eq : s = stepAMark (n + 1) := (sharpEmbed_pair hEq).symm.trans hmark
        rw [← hEq, hs_eq, sharpEmbed_mark]
      constructor
      · intro hopen V hV
        obtain ⟨ε, hε, hV_ball⟩ := Metric.mem_nhds_iff.mp hV
        let U : Set (sharpSpace n r) :=
          { z | dist (z.1.1, z.1.2.1) (stepAMark (n + 1)) < ε ∧
                z.1.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 2))) (1 / 3 : ℝ) }
        have hcont_pair : Continuous (fun z : sharpSpace n r => (z.1.1, z.1.2.1)) :=
          (continuous_fst.comp continuous_subtypeVal).prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal))
        have hU_open : IsOpen U :=
          (isOpen_lt (hcont_pair.dist continuous_const) continuous_const).inter
            (hball_open.preimage (continuous_sharpProj n r))
        have hxU : x ∈ U := ⟨by rw [hmark, dist_self]; exact hε, hx_ball⟩
        have hnbhd := hopen U (hU_open.mem_nhds hxU)
        refine Filter.mem_of_superset hnbhd ?_
        rintro y ⟨z, ⟨⟨hz_dist, hz_ball⟩, hz_iter⟩, rfl⟩
        refine ⟨⟨(z.1.1, z.1.2.1), sharpSpace_mem_stepASet z⟩, ⟨?_, (ih z hz_ball).mp hz_iter⟩, rfl⟩
        apply hV_ball
        show dist (z.1.1, z.1.2.1) s₀.1 < ε
        change dist (z.1.1, z.1.2.1) (x.1.1, x.1.2.1) < ε
        rwa [hmark]
      · intro hopen U hU
        rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
        obtain ⟨W, hW_nhds, hW_sub⟩ := hU
        rw [hx_eq] at hW_nhds
        obtain ⟨ε, hε, hW_ball⟩ := Metric.mem_nhds_iff.mp hW_nhds
        let V : Set (stepASet (n + 1)) :=
          { t | dist t.1 (stepAMark (n + 1)) < ε ∧
                t.1.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 2))) (1 / 3 : ℝ) }
        have hV_open : IsOpen V :=
          (isOpen_lt (continuous_subtypeVal.dist continuous_const) continuous_const).inter
            (hball_open.preimage (continuous_stepAProj (n + 1)))
        have hs₀V : s₀ ∈ V := ⟨by change dist (x.1.1, x.1.2.1) (stepAMark (n + 1)) < ε; rw [hmark, dist_self]; exact hε, hx_ball⟩
        have hnbhd := hopen V (hV_open.mem_nhds hs₀V)
        refine Filter.mem_of_superset hnbhd ?_
        rintro y ⟨t, ⟨⟨ht_dist, ht_ball⟩, ht_iter⟩, rfl⟩
        let i₀ : Fin r := ⟨0, by omega⟩
        have hz_mem : sharpEmbed n r i₀ t.1 ∈ sharpSpace n r :=
          Set.mem_iUnion.mpr ⟨i₀, t.1, ⟨t.2, ball_subset_sectorBase n r i₀ ht_ball⟩, rfl⟩
        let z : sharpSpace n r := ⟨sharpEmbed n r i₀ t.1, hz_mem⟩
        have hz_U : z ∈ U := by
          apply hW_sub
          apply hW_ball
          rw [Metric.mem_ball]
          have hdist1 : dist z.1.1 (sharpMark n r).1 < ε :=
            lt_of_le_of_lt (le_max_left _ _) ht_dist
          have hdist2a : dist z.1.2.1 (sharpMark n r).2.1 < ε :=
            lt_of_le_of_lt (le_max_right _ _) ht_dist
          have hdist2b : dist z.1.2.2 (sharpMark n r).2.2 < ε := by
            change dist (dist t.1 (stepAMark (n + 1)) • Pi.single i₀ (1 : ℝ)) 0 < ε
            rw [dist_zero_right, pi_norm_lt_iff hε]
            intro k
            by_cases hk : k = i₀
            · subst hk; simp [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, ht_dist]
            · simp [Pi.single_eq_of_ne hk, hε]
          exact max_lt hdist1 (max_lt hdist2a hdist2b)
        have hz_iter : z ∈ glaeserIter (sharpProj n r) k :=
          (ih z ht_ball).mpr ht_iter
        exact ⟨z, ⟨hz_U, hz_iter⟩, rfl⟩
    · obtain ⟨i, s, ⟨-, -⟩, hEq⟩ := Set.mem_iUnion.mp x.2
      have hs_eq : s = (x.1.1, x.1.2.1) := (sharpEmbed_pair hEq).symm
      have hdist_pos : 0 < dist s (stepAMark (n + 1)) := dist_pos.mpr (hs_eq ▸ hmark)
      have hxi_pos : 0 < x.1.2.2 i := by
        rw [← hEq]; simp [sharpEmbed, hdist_pos]
      have hcopy_of_pos : ∀ z : sharpSpace n r, 0 < z.1.2.2 i →
          z.1 = sharpEmbed n r i (z.1.1, z.1.2.1) := by
        intro z hz_pos
        obtain ⟨j, s', ⟨-, -⟩, hEq'⟩ := Set.mem_iUnion.mp z.2
        have hji : j = i := by
          by_contra hne
          rw [← hEq'] at hz_pos
          simp [sharpEmbed, Pi.single_eq_of_ne (Ne.symm hne)] at hz_pos
        subst hji
        have hpair : (z.1.1, z.1.2.1) = s' := sharpEmbed_pair hEq'
        rw [hpair, ← hEq']
      constructor
      · intro hopen V hV
        let U : Set (sharpSpace n r) :=
          { z | 0 < z.1.2.2 i ∧
                z.1.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 2))) (1 / 3 : ℝ) ∧
                (⟨(z.1.1, z.1.2.1), sharpSpace_mem_stepASet z⟩ : stepASet (n + 1)) ∈ V }
        have hmap_cont : Continuous (fun z : sharpSpace n r =>
            (⟨(z.1.1, z.1.2.1), sharpSpace_mem_stepASet z⟩ : stepASet (n + 1))) :=
          Continuous.subtype_mk
            ((continuous_fst.comp continuous_subtypeVal).prodMk
              (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal))) _
        have hU_nhds : U ∈ nhds x :=
          Filter.inter_mem
            ((isOpen_lt continuous_const ((continuous_apply i).comp
              (continuous_snd.comp (continuous_snd.comp continuous_subtypeVal)))).mem_nhds hxi_pos)
            (Filter.inter_mem
              ((hball_open.preimage (continuous_sharpProj n r)).mem_nhds hx_ball)
              (hmap_cont.continuousAt hV))
        have hnbhd := hopen U hU_nhds
        refine Filter.mem_of_superset hnbhd ?_
        rintro y ⟨z, ⟨⟨-, hz_ball, hzV⟩, hz_iter⟩, rfl⟩
        exact ⟨⟨(z.1.1, z.1.2.1), sharpSpace_mem_stepASet z⟩, ⟨hzV, (ih z hz_ball).mp hz_iter⟩, rfl⟩
      · intro hopen U hU
        rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
        obtain ⟨W, hW_nhds, hW_sub⟩ := hU
        let V : Set (stepASet (n + 1)) :=
          { t | t.1.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 2))) (1 / 3 : ℝ) ∧
                sharpEmbed n r i t.1 ∈ W }
        have hW_emb : W ∈ nhds (sharpEmbed n r i s₀.1) := by
          rw [← hcopy_of_pos x hxi_pos]
          exact hW_nhds
        have hV_nhds : V ∈ nhds s₀ :=
          Filter.inter_mem
            ((hball_open.preimage (continuous_stepAProj (n + 1))).mem_nhds (show stepAProj (n + 1) s₀ ∈ Metric.ball 0 (1 / 3) from hx_ball))
            (((continuous_sharpEmbed n r i).comp continuous_subtypeVal).continuousAt hW_emb)
        have hnbhd := hopen V hV_nhds
        refine Filter.mem_of_superset hnbhd ?_
        rintro y ⟨t, ⟨⟨ht_ball, htW⟩, ht_iter⟩, rfl⟩
        have hz_mem : sharpEmbed n r i t.1 ∈ sharpSpace n r :=
          Set.mem_iUnion.mpr ⟨i, t.1, ⟨t.2, ball_subset_sectorBase n r i ht_ball⟩, rfl⟩
        let z : sharpSpace n r := ⟨sharpEmbed n r i t.1, hz_mem⟩
        exact ⟨z, ⟨hW_sub htW, (ih z ht_ball).mpr ht_iter⟩, rfl⟩

/-- The identified mark survives through step `d - 1 = n + 1` and disappears at step `d = n + 2`! -/
theorem sharpMark_exact_removal (n : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    (⟨sharpMark n r, sharpMark_mem_sharpSpace n hr⟩ : sharpSpace n r) ∈
      glaeserIter (sharpProj n r) (n + 1) ∧
    (⟨sharpMark n r, sharpMark_mem_sharpSpace n hr⟩ : sharpSpace n r) ∉
      glaeserIter (sharpProj n r) (n + 2) := by
  have h0_ball : sharpProj n r ⟨sharpMark n r, sharpMark_mem_sharpSpace n hr⟩ ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 2))) (1 / 3 : ℝ) := by
    simp [sharpProj, sharpMark, stepAMark]
  have h1 := sharp_glaeserIter_ball n hr (n + 1) ⟨sharpMark n r, sharpMark_mem_sharpSpace n hr⟩ h0_ball
  have h2 := sharp_glaeserIter_ball n hr (n + 2) ⟨sharpMark n r, sharpMark_mem_sharpSpace n hr⟩ h0_ball
  rw [h1, h2]
  exact stepAMark_exact_removal (n + 1)

/-- The open sector lift `U_i ⊆ sharpCopy n r i` over `openSector n r i`. -/
noncomputable def sharpOpenSector (n r : ℕ) (i : Fin r) : Set (sharpSpace n r) :=
  { x | x.1 ∈ sharpCopy n r i ∧ x.1.1 ∈ openSector n r i }

lemma sharpOpenSector_subset_robustLocus (n : ℕ) {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    sharpOpenSector n r i ⊆ robustLocus (sharpProj n r) := by
  have hrange : closure (Set.range (sharpProj n r)) = Set.univ := by
    rw [(surjective_sharpProj n hr).range_eq, closure_univ]
  have hopen : IsOpen (sharpOpenSector n r i) := by
    have hEq : sharpOpenSector n r i =
        { x : sharpSpace n r | 0 < x.1.2.2 i ∧ x.1.1 ∈ openSector n r i } := by
      ext x
      simp only [sharpOpenSector, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx_copy, hx_open⟩
        refine ⟨?_, hx_open⟩
        obtain ⟨s, ⟨-, -⟩, hEq⟩ := hx_copy
        have hs_ne : s ≠ stepAMark (n + 1) := by
          intro h
          have hy0 : x.1.1 = 0 := by rw [← hEq, h]; rfl
          have hne := openSector_lastCoord_ne_zero n r i hx_open
          rw [hy0] at hne
          exact hne (by simp [lastCoord])
        rw [← hEq]
        simp [sharpEmbed, dist_pos.mpr hs_ne]
      · rintro ⟨hpos, hx_open⟩
        refine ⟨?_, hx_open⟩
        obtain ⟨j, s, hs_mem, hEq⟩ := Set.mem_iUnion.mp x.2
        have hji : j = i := by
          by_contra hne
          rw [← hEq] at hpos
          simp [sharpEmbed, Pi.single_eq_of_ne (Ne.symm hne)] at hpos
        subst hji
        exact ⟨s, hs_mem, hEq⟩
    rw [hEq]
    exact (isOpen_lt continuous_const ((continuous_apply i).comp
      (continuous_snd.comp (continuous_snd.comp continuous_subtypeVal)))).inter
      ((isOpen_openSector n r i).preimage (continuous_sharpProj n r))
  apply interior_maximal _ hopen
  intro x ⟨hx_copy, hx_open⟩ U hU
  rw [hrange, nhdsWithin_univ]
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
  obtain ⟨W, hW_nhds, hW_sub⟩ := hU
  obtain ⟨s, ⟨hs_A, -⟩, hEq⟩ := hx_copy
  have hs1 : x.1.1 = s.1 := (sharpEmbed_fst hEq).1
  have hs_last : lastCoord s.1 ≠ 0 := hs1 ▸ openSector_lastCoord_ne_zero n r i hx_open
  have hs_R : (⟨s, hs_A⟩ : stepASet (n + 1)) ∈ robustLocus (stepAProj (n + 1)) :=
    stepA_nonzero_last_subset_robustLocus n hs_last
  have hs_O : (⟨s, hs_A⟩ : stepASet (n + 1)) ∈ openLocus (stepAProj (n + 1)) :=
    robustLocus_subset_openLocus _ hs_R
  let V : Set (stepASet (n + 1)) :=
    { t | t.1.1 ∈ openSector n r i ∧ sharpEmbed n r i t.1 ∈ W }
  have hW_emb : W ∈ nhds (sharpEmbed n r i s) := by rwa [hEq]
  have hV_nhds : V ∈ nhds (⟨s, hs_A⟩ : stepASet (n + 1)) :=
    Filter.inter_mem
      (((isOpen_openSector n r i).preimage (continuous_stepAProj (n + 1))).mem_nhds
        (by show s.1 ∈ openSector n r i; rwa [← hs1]))
      (((continuous_sharpEmbed n r i).comp continuous_subtypeVal).continuousAt hW_emb)
  have hnbhd := hs_O V hV_nhds
  rw [range_stepAProj (n + 1), closure_univ, nhdsWithin_univ] at hnbhd
  have hx1 : sharpProj n r x = stepAProj (n + 1) ⟨s, hs_A⟩ := hs1
  rw [hx1]
  refine Filter.mem_of_superset hnbhd ?_
  rintro y ⟨t, ⟨ht_open, htW⟩, rfl⟩
  have hz_mem : sharpEmbed n r i t.1 ∈ sharpSpace n r :=
    Set.mem_iUnion.mpr ⟨i, t.1, ⟨t.2, Or.inl (openSector_subset_sectorCone n r i ht_open)⟩, rfl⟩
  exact ⟨⟨sharpEmbed n r i t.1, hz_mem⟩, hW_sub htW, rfl⟩

/-- `sharpOpenSector n r i` is connected (homeomorphic to `openSector n r i × AuxCube (n + 1)`). -/
lemma isConnected_sharpOpenSector (n : ℕ) {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    IsConnected (sharpOpenSector n r i) := by
  have haux_conn : IsConnected (AuxCube (n + 1)) := by
    have hpc : IsPathConnected (AuxCube (n + 1)) :=
      ⟨auxZero (n + 1), auxZero_mem_auxCube (n + 1), fun w hw =>
        ⟨{
          toFun := fun t => auxLerp (n + 1) (t : ℝ) (auxZero (n + 1)) w
          continuous_toFun := (continuous_auxLerp (n + 1) (auxZero (n + 1)) w).comp continuous_subtypeVal
          source' := auxLerp_zero _ _ _
          target' := auxLerp_one _ _ _
        }, fun t => auxLerp_mem_auxCube (n + 1) t.2.1 t.2.2 (auxZero_mem_auxCube (n + 1)) hw⟩⟩
    exact hpc.isConnected
  let sgn : ℝ := if i.1 < r - 1 then 1 else -1
  let mapF : (openSector n r i) × (AuxCube (n + 1)) → sharpSpace n r := fun p =>
    let y := p.1.1
    let w := p.2.1
    let s : EuclideanSpace ℝ (Fin (n + 2)) × AuxSpace (n + 2) :=
      (y, (w, sgn * stepAHeight n (initVec y, w)))
    have hs : s ∈ stepASet (n + 1) := by
      refine ⟨p.2.2, ?_⟩
      have hy_open := p.1.2
      unfold openSector at hy_open
      split_ifs at hy_open ⊢
      · left; exact ⟨le_of_lt hy_open.1, by simp [s, sgn, ‹i.1 < r - 1›, stepAHeight]⟩
      · right; exact ⟨le_of_lt hy_open, by simp [s, sgn, ‹¬ i.1 < r - 1›, stepAHeight]⟩
    ⟨sharpEmbed n r i s, Set.mem_iUnion.mpr ⟨i, s, ⟨hs, Or.inl (openSector_subset_sectorCone n r i p.1.2)⟩, rfl⟩⟩
  have hcont : Continuous mapF := by
    apply Continuous.subtype_mk
    apply (continuous_sharpEmbed n r i).comp
    exact (continuous_subtypeVal.comp continuous_fst).prodMk
      ((continuous_subtypeVal.comp continuous_snd).prodMk
        (continuous_const.mul ((continuous_stepAHeight n).comp
          ((continuous_initVec.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
            (continuous_subtypeVal.comp continuous_snd)))))
  have him : mapF '' Set.univ = sharpOpenSector n r i := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, sharpOpenSector, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨y, hy⟩, ⟨w, hw⟩⟩, rfl⟩
      have hs' : (y, (w, sgn * stepAHeight n (initVec y, w))) ∈ stepASet (n + 1) := by
        refine ⟨hw, ?_⟩
        have hy' := hy
        unfold openSector at hy'
        split_ifs at hy' ⊢
        · left; exact ⟨le_of_lt hy'.1, by simp [sgn, ‹i.1 < r - 1›, stepAHeight]⟩
        · right; exact ⟨le_of_lt hy', by simp [sgn, ‹¬ i.1 < r - 1›, stepAHeight]⟩
      exact ⟨⟨(y, (w, sgn * stepAHeight n (initVec y, w))),
        ⟨hs', Or.inl (openSector_subset_sectorCone n r i hy)⟩, rfl⟩, hy⟩
    · rintro ⟨⟨⟨y, ⟨w, z⟩⟩, ⟨hs, -⟩, hEq⟩, hx_open⟩
      have hy_eq : x.1.1 = y := (sharpEmbed_fst hEq).1
      have hy_open : y ∈ openSector n r i := hy_eq ▸ hx_open
      refine ⟨⟨⟨y, hy_open⟩, ⟨w, hs.1⟩⟩, Subtype.ext ?_⟩
      rw [← hEq]
      have hz_match : sgn * stepAHeight n (initVec y, w) = z := by
        have hy_open' := hy_open
        unfold openSector at hy_open'
        split_ifs at hy_open' ⊢
        · rcases hs.2 with ⟨-, hz⟩ | ⟨hle, -⟩
          · have hz' : z = stepAHeight n (initVec y, w) := hz
            simp only [sgn, ‹i.1 < r - 1›, ↓reduceIte, one_mul, hz']
          · linarith [hy_open'.1]
        · rcases hs.2 with ⟨hge, -⟩ | ⟨-, hz⟩
          · have : lastCoord y < 0 := hy_open'; linarith
          · have hz' : z = -stepAHeight n (initVec y, w) := hz
            simp only [sgn, ‹¬ i.1 < r - 1›, ↓reduceIte, neg_mul, one_mul, hz']
      change sharpEmbed n r i (y, (w, sgn * stepAHeight n (initVec y, w))) =
        sharpEmbed n r i (y, (w, z))
      rw [hz_match]
  rw [← him]
  have : ConnectedSpace (openSector n r i) := Subtype.connectedSpace (isConnected_openSector n hr i)
  have : ConnectedSpace (AuxCube (n + 1)) := Subtype.connectedSpace haux_conn
  exact isConnected_univ.image mapF hcont.continuousOn

/-- The identified mark lies in the closure of `sharpOpenSector n r i`! -/
lemma sharpMark_mem_closure_sharpOpenSector (n : ℕ) {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    (⟨sharpMark n r, sharpMark_mem_sharpSpace n hr⟩ : sharpSpace n r) ∈
      closure (sharpOpenSector n r i) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let v := sectorWitness n r i
  have hv_open : v ∈ openSector n r i := sectorWitness_mem_openSector n hr i
  let sgn : ℝ := if i.1 < r - 1 then 1 else -1
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + 2)) × AuxSpace (n + 2) := fun t =>
    (t • v, (auxZero (n + 1), sgn * stepAHeight n (initVec (t • v), auxZero (n + 1))))
  have hγ_cont : Continuous γ :=
    (continuous_id.smul continuous_const).prodMk
      (continuous_const.prodMk (continuous_const.mul
        ((continuous_stepAHeight n).comp
          ((continuous_initVec.comp (continuous_id.smul continuous_const)).prodMk continuous_const))))
  have hγ0 : γ 0 = stepAMark (n + 1) := by
    have hinit0 : initVec (0 : EuclideanSpace ℝ (Fin (n + 2))) = 0 := by ext k; simp [initVec]
    have hh0 : stepAHeight n (0, auxZero (n + 1)) = 0 := by
      rw [stepAHeight_eq_zero_iff]; exact stepAMark_mem n
    change ((0 : ℝ) • v, (auxZero (n + 1), sgn * stepAHeight n (initVec ((0 : ℝ) • v), auxZero (n + 1)))) =
      (0, (auxZero (n + 1), 0))
    rw [zero_smul, hinit0, hh0, mul_zero]
  have hcomp_cont : Continuous (fun t : ℝ => sharpEmbed n r i (γ t)) :=
    (continuous_sharpEmbed n r i).comp hγ_cont
  have hnhds : (fun t : ℝ => sharpEmbed n r i (γ t)) ⁻¹' Metric.ball (sharpMark n r) ε ∈ nhds (0 : ℝ) :=
    hcomp_cont.continuousAt (by rw [hγ0, sharpEmbed_mark]; exact Metric.ball_mem_nhds _ hε)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let t₀ := δ / 2
  have ht₀_pos : 0 < t₀ := half_pos hδ
  have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht₀_pos]; exact half_lt_self hδ
  have htv_open : t₀ • v ∈ openSector n r i := by
    unfold openSector at hv_open ⊢
    split_ifs at hv_open ⊢
    · have h0 : (t₀ • v) 0 = t₀ * v 0 := by simp
      have hlast : lastCoord (t₀ • v) = t₀ * lastCoord v := by simp [lastCoord]
      simp only [Set.mem_ofPred_eq, h0, hlast]
      exact ⟨mul_pos ht₀_pos hv_open.1, by nlinarith [hv_open.2.1], by nlinarith [hv_open.2.2]⟩
    · show lastCoord (t₀ • v) < 0
      have hlast : lastCoord (t₀ • v) = t₀ * lastCoord v := by simp [lastCoord]
      rw [hlast]; exact mul_neg_of_pos_of_neg ht₀_pos hv_open
  have hγ_mem : γ t₀ ∈ stepASet (n + 1) := by
    refine ⟨auxZero_mem_auxCube (n + 1), ?_⟩
    have htv := htv_open
    unfold openSector at htv
    split_ifs at htv ⊢
    · left; exact ⟨le_of_lt htv.1, by simp [γ, sgn, ‹i.1 < r - 1›, stepAHeight]⟩
    · right; exact ⟨le_of_lt htv, by simp [γ, sgn, ‹¬ i.1 < r - 1›, stepAHeight]⟩
  have hx_mem : sharpEmbed n r i (γ t₀) ∈ sharpSpace n r :=
    Set.mem_iUnion.mpr ⟨i, γ t₀, ⟨hγ_mem, Or.inl (openSector_subset_sectorCone n r i htv_open)⟩, rfl⟩
  refine ⟨⟨sharpEmbed n r i (γ t₀), hx_mem⟩, ⟨⟨γ t₀, ⟨hγ_mem, Or.inl (openSector_subset_sectorCone n r i htv_open)⟩, rfl⟩, htv_open⟩, ?_⟩
  rw [Subtype.dist_eq, dist_comm]
  exact hδ_sub ht₀_ball

lemma sharpProj_image_sharpOpenSector (n : ℕ) {r : ℕ} (i : Fin r) :
    sharpProj n r '' sharpOpenSector n r i = openSector n r i := by
  ext y
  constructor
  · rintro ⟨x, ⟨-, hx_open⟩, rfl⟩
    exact hx_open
  · intro hy_open
    let sgn : ℝ := if i.1 < r - 1 then 1 else -1
    let s : EuclideanSpace ℝ (Fin (n + 2)) × AuxSpace (n + 2) :=
      (y, (auxZero (n + 1), sgn * stepAHeight n (initVec y, auxZero (n + 1))))
    have hs : s ∈ stepASet (n + 1) := by
      refine ⟨auxZero_mem_auxCube (n + 1), ?_⟩
      have hy := hy_open
      unfold openSector at hy
      split_ifs at hy ⊢
      · left; exact ⟨le_of_lt hy.1, by simp [s, sgn, ‹i.1 < r - 1›, stepAHeight]⟩
      · right; exact ⟨le_of_lt hy, by simp [s, sgn, ‹¬ i.1 < r - 1›, stepAHeight]⟩
    have hx_mem : sharpEmbed n r i s ∈ sharpSpace n r :=
      Set.mem_iUnion.mpr ⟨i, s, ⟨hs, Or.inl (openSector_subset_sectorCone n r i hy_open)⟩, rfl⟩
    exact ⟨⟨sharpEmbed n r i s, hx_mem⟩,
      ⟨⟨s, ⟨hs, Or.inl (openSector_subset_sectorCone n r i hy_open)⟩, rfl⟩, hy_open⟩, rfl⟩

/-- **Theorem 2 (Sharpness for Coverage, `STABLE-CORE.md` §2)**:
For every `d = n + 2 ≥ 2` and every `r ≥ 2`, `sharpSpace n r` is closed and connected,
`sharpProj n r : sharpSpace n r → ℝ^d` is a proper surjective linear projection, and on
the unit sphere `S = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1`:
1. For every step `j < n + 2`, there is a SINGLE connected component of
   `P_j = glaeserIter (sharpProj n r) j` whose closed output is all of `ℝ^d` (hence covers `S`).
2. At step `d = n + 2`, and equally for `stableCore (sharpProj n r)` and `robustLocus (sharpProj n r)`,
   on the unit sphere `S`, for every `1 ≤ k < r` the `k`-member menu error is strictly positive,
   and for `k = r` the `r`-member menu error is `0`! -/
theorem theorem2_sharpness_coverage (n : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1
    IsClosed (sharpSpace n r) ∧
    IsConnected (sharpSpace n r) ∧
    IsProperMap (sharpProj n r) ∧
    Function.Surjective (sharpProj n r) ∧
    (∀ j < n + 2,
      ∃ c : ConnectedComponents (glaeserIter (sharpProj n r) j),
        S ⊆ closure (sharpProj n r '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})))) ∧
    (∀ k, 1 ≤ k → k < r →
      0 < W (fun c : ConnectedComponents (glaeserIter (sharpProj n r) (n + 2)) =>
              sharpProj n r '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))) S k ∧
      0 < W_M (sharpProj n r) S k ∧
      0 < W_R (sharpProj n r) S k) ∧
    (W (fun c : ConnectedComponents (glaeserIter (sharpProj n r) (n + 2)) =>
          sharpProj n r '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))) S r = 0 ∧
     W_M (sharpProj n r) S r = 0 ∧
     W_R (sharpProj n r) S r = 0) := by
  intro S
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := ⟨sectorWitness n r ⟨0, by omega⟩, sectorWitness_mem_sphere n r _⟩
  let m : sharpSpace n r := ⟨sharpMark n r, sharpMark_mem_sharpSpace n hr⟩
  have hbefore : ∀ j < n + 2,
      ∃ c : ConnectedComponents (glaeserIter (sharpProj n r) j),
        S ⊆ closure (sharpProj n r '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))) := by
    intro j hj
    have hm_j : m ∈ glaeserIter (sharpProj n r) j :=
      glaeserIter_antitone (sharpProj n r) (by omega : j ≤ n + 1)
        (sharpMark_exact_removal n hr).1
    let c : ConnectedComponents (glaeserIter (sharpProj n r) j) :=
      ConnectedComponents.mk ⟨m, hm_j⟩
    refine ⟨c, ?_⟩
    have hsub_i : ∀ i : Fin r, sharpOpenSector n r i ⊆
        Subtype.val '' (ConnectedComponents.mk ⁻¹' {c} : Set (glaeserIter (sharpProj n r) j)) := by
      intro i
      have hUi_sub : sharpOpenSector n r i ⊆ glaeserIter (sharpProj n r) j :=
        (sharpOpenSector_subset_robustLocus n hr i).trans
          ((robustLocus_subset_stableCore _).trans (stableCore_subset_glaeserIter _ j))
      have hA_conn : IsConnected (sharpOpenSector n r i ∪ {m}) := by
        have hsub1 : sharpOpenSector n r i ⊆ sharpOpenSector n r i ∪ {m} := Set.subset_union_left
        have hsub2 : sharpOpenSector n r i ∪ {m} ⊆ closure (sharpOpenSector n r i) :=
          Set.union_subset subset_closure
            (Set.singleton_subset_iff.mpr (sharpMark_mem_closure_sharpOpenSector n hr i))
        exact ⟨⟨m, Or.inr rfl⟩, (isConnected_sharpOpenSector n hr i).isPreconnected.subset_closure hsub1 hsub2⟩
      have hA_sub : sharpOpenSector n r i ∪ {m} ⊆ glaeserIter (sharpProj n r) j :=
        Set.union_subset hUi_sub (Set.singleton_subset_iff.mpr hm_j)
      have hA_pre : IsPreconnected (Subtype.val ⁻¹' (sharpOpenSector n r i ∪ {m}) :
          Set (glaeserIter (sharpProj n r) j)) := by
        have him : Subtype.val '' (Subtype.val ⁻¹' (sharpOpenSector n r i ∪ {m}) :
            Set (glaeserIter (sharpProj n r) j)) = sharpOpenSector n r i ∪ {m} :=
          Set.image_preimage_eq_iff.mpr (by simpa using hA_sub)
        exact (Topology.IsInducing.subtypeVal.isPreconnected_image
          (s := Subtype.val ⁻¹' (sharpOpenSector n r i ∪ {m}))).mp (him.symm ▸ hA_conn.isPreconnected)
      intro x hx
      have hmem : (⟨x, hUi_sub hx⟩ : glaeserIter (sharpProj n r) j) ∈ connectedComponent ⟨m, hm_j⟩ :=
        hA_pre.subset_connectedComponent (show (⟨m, hm_j⟩ : glaeserIter (sharpProj n r) j) ∈ Subtype.val ⁻¹' (sharpOpenSector n r i ∪ {m}) from Or.inr rfl) (Or.inl hx)
      exact ⟨⟨x, hUi_sub hx⟩, ConnectedComponents.coe_eq_coe'.mpr hmem, rfl⟩
    intro y _
    have hy_mem : y ∈ ⋃ i : Fin r, sectorCone n r i := by
      rw [iUnion_sectorCone_eq_univ n hr]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy_mem
    rw [← closure_openSector_eq n hr i, ← sharpProj_image_sharpOpenSector n i] at hi
    exact closure_mono (Set.image_mono (hsub_i i)) hi
  have hstep_d : ∀ (E : Set (sharpSpace n r)),
      (∀ i : Fin r, sharpOpenSector n r i ⊆ E) →
      m ∉ E →
      (∀ k, 1 ≤ k → k < r →
        0 < W (fun c : ConnectedComponents E =>
                sharpProj n r '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))) S k) ∧
      W (fun c : ConnectedComponents E =>
          sharpProj n r '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))) S r = 0 := by
    intro E hE_open hm_not_E
    let Sfam : ConnectedComponents E → Set (EuclideanSpace ℝ (Fin (n + 2))) :=
      fun c => sharpProj n r '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))
    have hcomp_copy : ∀ c : ConnectedComponents E,
        ∃ i : Fin r, closure (Sfam c) ⊆ sectorBase n r i := by
      intro c
      obtain ⟨⟨x₀, hx₀E⟩, rfl⟩ := Quotient.exists_rep c
      have hx₀_ne : x₀ ≠ m := fun h => hm_not_E (h ▸ hx₀E)
      obtain ⟨i, s₀, ⟨-, -⟩, hEq₀⟩ := Set.mem_iUnion.mp x₀.2
      have hx₀_pos : 0 < x₀.1.2.2 i := by
        have hs₀_ne : s₀ ≠ stepAMark (n + 1) := by
          intro h
          apply hx₀_ne
          apply Subtype.ext
          rw [← hEq₀, h, sharpEmbed_mark]
        rw [← hEq₀]
        simp [sharpEmbed, dist_pos.mpr hs₀_ne]
      let U : Set (sharpSpace n r) := { z | 0 < z.1.2.2 i }
      let V : Set (sharpSpace n r) := { z | ∃ j : Fin r, j ≠ i ∧ 0 < z.1.2.2 j }
      have hU_open : IsOpen U :=
        isOpen_lt continuous_const ((continuous_apply i).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtypeVal)))
      have hV_open : IsOpen V := by
        have hEqV : V = ⋃ j : { j : Fin r // j ≠ i }, { z : sharpSpace n r | 0 < z.1.2.2 j.1 } := by
          ext z; simp [V]
        rw [hEqV]
        exact isOpen_iUnion fun j => isOpen_lt continuous_const ((continuous_apply j.1).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtypeVal)))
      let C : Set (sharpSpace n r) := Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk ⟨x₀, hx₀E⟩} : Set E)
      have hC_conn : IsPreconnected C := by
        have hEqC : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk ⟨x₀, hx₀E⟩} : Set E) =
            connectedComponent ⟨x₀, hx₀E⟩ := by
          ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
          exact ConnectedComponents.coe_eq_coe'
        change IsPreconnected (Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk ⟨x₀, hx₀E⟩} : Set E))
        rw [hEqC]
        exact (isConnected_connectedComponent.image Subtype.val continuous_subtypeVal.continuousOn).isPreconnected
      have hC_sub_UV : C ⊆ U ∪ V := by
        rintro z ⟨⟨z', hz'E⟩, -, rfl⟩
        have hz'_ne : z' ≠ m := fun h => hm_not_E (h ▸ hz'E)
        obtain ⟨j, s', ⟨-, -⟩, hEq'⟩ := Set.mem_iUnion.mp z'.2
        have hs'_ne : s' ≠ stepAMark (n + 1) := by
          intro h; apply hz'_ne; apply Subtype.ext; rw [← hEq', h, sharpEmbed_mark]
        have hj_pos : 0 < z'.1.2.2 j := by rw [← hEq']; simp [sharpEmbed, dist_pos.mpr hs'_ne]
        by_cases hji : j = i
        · left; subst hji; exact hj_pos
        · right; exact ⟨j, hji, hj_pos⟩
      have hC_disj : C ∩ (U ∩ V) = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        rintro - hzU ⟨j, hji, hzV⟩
        have hzU' : 0 < z.1.2.2 i := hzU
        obtain ⟨k, s', ⟨-, -⟩, hEq'⟩ := Set.mem_iUnion.mp z.2
        have hki : k = i := by
          by_contra hne; rw [← hEq'] at hzU'
          simp [sharpEmbed, Pi.single_eq_of_ne (Ne.symm hne)] at hzU'
        have hkj : k = j := by
          by_contra hne; rw [← hEq'] at hzV
          simp [sharpEmbed, Pi.single_eq_of_ne (Ne.symm hne)] at hzV
        exact hji (hkj.symm.trans hki)
      have hx₀C : x₀ ∈ C := ⟨⟨x₀, hx₀E⟩, rfl, rfl⟩
      have hC_sub_U : C ⊆ U := by
        rcases isPreconnected_subset_left_or_right hC_conn hU_open hV_open hC_sub_UV hC_disj with h1 | h2
        · exact h1
        · exfalso
          have hx₀V := h2 hx₀C
          exact Set.notMem_empty x₀ (hC_disj ▸ ⟨hx₀C, hx₀_pos, hx₀V⟩)
      refine ⟨i, closure_minimal ?_ (isClosed_sectorBase n r i)⟩
      rintro y ⟨z, hzC, rfl⟩
      have hzU : 0 < z.1.2.2 i := hC_sub_U hzC
      obtain ⟨j, s', ⟨-, hs'F⟩, hEq'⟩ := Set.mem_iUnion.mp z.2
      have hji : j = i := by
        by_contra hne; rw [← hEq'] at hzU
        simp [sharpEmbed, Pi.single_eq_of_ne (Ne.symm hne)] at hzU
      subst hji
      have hy_eq : sharpProj n r z = s'.1 := (sharpEmbed_fst hEq').1
      rwa [hy_eq]
    have hlift_i : ∀ i : Fin r, ∃ c : ConnectedComponents E, sectorCone n r i ⊆ closure (Sfam c) := by
      intro i
      have hUi_conn := isConnected_sharpOpenSector n hr i
      obtain ⟨x₀, hx₀⟩ := hUi_conn.nonempty
      let c : ConnectedComponents E := ConnectedComponents.mk ⟨x₀, hE_open i hx₀⟩
      refine ⟨c, ?_⟩
      have hUi_pre : IsPreconnected (Subtype.val ⁻¹' sharpOpenSector n r i : Set E) := by
        have him : Subtype.val '' (Subtype.val ⁻¹' sharpOpenSector n r i : Set E) = sharpOpenSector n r i :=
          Set.image_preimage_eq_iff.mpr (by simpa using hE_open i)
        exact (Topology.IsInducing.subtypeVal.isPreconnected_image
          (s := Subtype.val ⁻¹' sharpOpenSector n r i)).mp (him.symm ▸ hUi_conn.isPreconnected)
      have hsub : sharpOpenSector n r i ⊆ Subtype.val '' (ConnectedComponents.mk ⁻¹' {c} : Set E) := by
        intro x hx
        have hmem : (⟨x, hE_open i hx⟩ : E) ∈ connectedComponent ⟨x₀, hE_open i hx₀⟩ :=
          hUi_pre.subset_connectedComponent hx₀ hx
        exact ⟨⟨x, hE_open i hx⟩, ConnectedComponents.coe_eq_coe'.mpr hmem, rfl⟩
      rw [← closure_openSector_eq n hr i, ← sharpProj_image_sharpOpenSector n i]
      exact closure_mono (Set.image_mono hsub)
    have hpos_dist : ∀ i j : Fin r, j ≠ i →
        0 < Metric.infDist (sectorWitness n r i) (sectorBase n r j) := by
      intro i j hne
      have hne_base : (sectorBase n r j).Nonempty := ⟨0, Or.inr (by simp)⟩
      have hnot := sectorWitness_not_mem_sectorBase_of_ne n hr hne
      have hneq0 : Metric.infDist (sectorWitness n r i) (sectorBase n r j) ≠ 0 := by
        intro h0
        exact hnot (((isClosed_sectorBase n r j).mem_iff_infDist_zero hne_base).mpr h0)
      exact lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hneq0)
    let pairs : Finset (Fin r × Fin r) := Finset.univ.filter (fun p => p.2 ≠ p.1)
    have h01_ne : (⟨1, by omega⟩ : Fin r) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    have hpairs_ne : pairs.Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01_ne⟩⟩
    let δ := pairs.inf' hpairs_ne (fun p => Metric.infDist (sectorWitness n r p.1) (sectorBase n r p.2))
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      rw [Finset.lt_inf'_iff]
      intro p hp
      exact hpos_dist p.1 p.2 (Finset.mem_filter.mp hp).2
    have hδ_le : ∀ i j : Fin r, j ≠ i →
        δ ≤ Metric.infDist (sectorWitness n r i) (sectorBase n r j) := by
      intro i j hne
      exact Finset.inf'_le (s := pairs) (b := (i, j))
        (fun p : Fin r × Fin r => Metric.infDist (sectorWitness n r p.1) (sectorBase n r p.2))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hne⟩)
    obtain ⟨c₀, -⟩ := hlift_i ⟨0, by omega⟩
    constructor
    · intro k hk1 hkr
      have hge_δ : δ ≤ W Sfam S k := by
        unfold W
        apply le_csInf
        · exact ⟨_, {c₀}, Finset.singleton_nonempty c₀, by simpa using hk1, rfl⟩
        · rintro _ ⟨T, hTne, hTcard, rfl⟩
          choose ι hι using hcomp_copy
          have hcard_lt : (T.image ι).card < Fintype.card (Fin r) := by
            rw [Fintype.card_fin]
            exact lt_of_le_of_lt Finset.card_image_le (lt_of_le_of_lt hTcard hkr)
          have hmiss : ∃ i₀ : Fin r, i₀ ∉ T.image ι := by
            by_contra hall
            push Not at hall
            have heq : T.image ι = Finset.univ := Finset.eq_univ_of_forall hall
            rw [heq, Finset.card_univ] at hcard_lt
            exact lt_irrefl _ hcard_lt
          obtain ⟨i₀, hi₀⟩ := hmiss
          have hpt : δ ≤ menuPointErr Sfam T hTne (sectorWitness n r i₀) := by
            unfold menuPointErr
            rw [Finset.le_inf'_iff]
            intro c hcT
            have hne : ι c ≠ i₀ := fun h => hi₀ (Finset.mem_image.mpr ⟨c, hcT, h⟩)
            have hSfam_ne : (closure (Sfam c)).Nonempty := by
              obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe c
              exact ⟨sharpProj n r x.1, subset_closure ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩⟩
            exact (hδ_le i₀ (ι c) hne).trans
              (Metric.infDist_le_infDist_of_subset (hι c) hSfam_ne)
          exact hpt.trans (le_csSup (hS_comp.image (continuous_menuPointErr Sfam T hTne)).bddAbove
            ⟨sectorWitness n r i₀, sectorWitness_mem_sphere n r i₀, rfl⟩)
      exact lt_of_lt_of_le hδ_pos hge_δ
    · classical
      choose ci hci using hlift_i
      let T : Finset (ConnectedComponents E) := Finset.univ.image ci
      have hTne : T.Nonempty := ⟨ci ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
      have hTcard : T.card ≤ r := by
        calc T.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
          _ = r := by simp
      have hle0 : W Sfam S r ≤ 0 := by
        have hmenu : menuErr Sfam S T hTne ≤ 0 := by
          unfold menuErr
          apply csSup_le (hS_ne.image _)
          rintro _ ⟨y, -, rfl⟩
          have hy_mem : y ∈ ⋃ i : Fin r, sectorCone n r i := by
            rw [iUnion_sectorCone_eq_univ n hr]; trivial
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy_mem
          have hmem_T : ci i ∈ T := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          calc menuPointErr Sfam T hTne y
              ≤ strategyErr Sfam (ci i) y := Finset.inf'_le _ hmem_T
            _ = 0 := Metric.infDist_zero_of_mem (hci i hi)
        calc W Sfam S r
            ≤ menuErr Sfam S T hTne := by
              unfold W
              apply csInf_le
              · refine ⟨0, ?_⟩
                rintro _ ⟨T', hT'ne, -, rfl⟩
                unfold menuErr
                obtain ⟨x₀, hx₀⟩ := hS_ne
                exact le_trans (menuPointErr_nonneg _ T' hT'ne x₀)
                  (le_csSup (hS_comp.image (continuous_menuPointErr _ T' hT'ne)).bddAbove ⟨x₀, hx₀, rfl⟩)
              · exact ⟨T, hTne, hTcard, rfl⟩
          _ ≤ 0 := hmenu
      have hge0 : 0 ≤ W Sfam S r := by
        unfold W
        apply le_csInf
        · exact ⟨_, T, hTne, hTcard, rfl⟩
        · rintro _ ⟨T', hT'ne, -, rfl⟩
          unfold menuErr
          obtain ⟨x₀, hx₀⟩ := hS_ne
          exact le_trans (menuPointErr_nonneg _ T' hT'ne x₀)
            (le_csSup (hS_comp.image (continuous_menuPointErr _ T' hT'ne)).bddAbove ⟨x₀, hx₀, rfl⟩)
      exact le_antisymm hle0 hge0
  have hPd := hstep_d (glaeserIter (sharpProj n r) (n + 2))
    (fun i => (sharpOpenSector_subset_robustLocus n hr i).trans
      ((robustLocus_subset_stableCore _).trans (stableCore_subset_glaeserIter _ _)))
    (sharpMark_exact_removal n hr).2
  have hM := hstep_d (stableCore (sharpProj n r))
    (fun i => (sharpOpenSector_subset_robustLocus n hr i).trans (robustLocus_subset_stableCore _))
    (fun h => (sharpMark_exact_removal n hr).2 (stableCore_subset_glaeserIter _ (n + 2) h))
  have hR := hstep_d (robustLocus (sharpProj n r))
    (fun i => sharpOpenSector_subset_robustLocus n hr i)
    (fun h => (sharpMark_exact_removal n hr).2
      (stableCore_subset_glaeserIter _ (n + 2) (robustLocus_subset_stableCore _ h)))
  have hR_eq : ∀ k, W_R (sharpProj n r) S k =
      W (fun c : ConnectedComponents (robustLocus (sharpProj n r)) =>
          sharpProj n r '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))) S k := by
    intro k
    unfold W_R
    congr 1
    ext c y
    simp only [Set.mem_image, componentSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, ⟨hxR, hmk⟩, rfl⟩
      exact ⟨x, ⟨⟨x, hxR⟩, hmk, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨⟨x', hx'R⟩, hmk, rfl⟩, rfl⟩
      exact ⟨x', ⟨hx'R, hmk⟩, rfl⟩
  refine ⟨isClosed_sharpSpace n r, isConnected_sharpSpace n hr,
    isProperMap_sharpProj n r, surjective_sharpProj n hr, hbefore, ?_, ?_⟩
  · intro k hk1 hkr
    exact ⟨hPd.1 k hk1 hkr, hM.1 k hk1 hkr, (hR_eq k) ▸ hR.1 k hk1 hkr⟩
  · exact ⟨hPd.2, hM.2, (hR_eq r) ▸ hR.2⟩

end SharpSpace

end StructureCompetition
