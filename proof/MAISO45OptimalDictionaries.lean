module

public import MAISO45

@[expose] public section

/-!
# O45 compact maximization in the original dictionary model
-/

open Set MeasureTheory
open scoped Interval BigOperators

namespace MAIS.O45OptimalDictionaries

open MAIS.O45 MAIS.Planar

noncomputable section

variable {ι : Type*} [Fintype ι]

def codeBox (ι : Type*) (B : ℝ) : Set (ι → ℝ) :=
  Set.pi univ fun _ => Icc 0 B

omit [Fintype ι] in
private theorem codeBox_compact (B : ℝ) : IsCompact (codeBox ι B) :=
  isCompact_univ_pi fun _ => isCompact_Icc

omit [Fintype ι] in
private theorem codeBox_nonempty {B : ℝ} (hB : 0 ≤ B) : (codeBox ι B).Nonempty :=
  ⟨fun _ => 0, fun _ _ => ⟨le_rfl, hB⟩⟩

private theorem codeGain_continuous (τ : ℝ) :
    Continuous (fun p : ((ι → Plane) × Plane) × (ι → ℝ) => codeGain τ p.1.1 p.1.2 p.2) := by
  unfold codeGain dot reconstruction
  fun_prop

private theorem codeGain_bound (τ : ℝ) (D : ι → Plane) (h : Plane) (z : ι → ℝ) :
    codeGain τ D h z ≤ dot h h - 2 * τ * ∑ i, z i := by
  simp only [codeGain, dot]
  nlinarith only [sq_nonneg (h.1 - (reconstruction D z).1),
    sq_nonneg (h.2 - (reconstruction D z).2)]

private theorem codeGain_zero (τ : ℝ) (D : ι → Plane) (h : Plane) :
    codeGain τ D h (fun _ => 0) = 0 := by
  simp [codeGain, dot, reconstruction]

/-- On any bounded input set, one compact box suffices for all dictionaries,
including nonunit atoms. -/
theorem dictionaryGain_eq_compact {τ B : ℝ} {D : ι → Plane} {h : Plane}
    (hτ : 0 < τ) (hB : 0 ≤ B) (hh : dot h h ≤ 2 * τ * B) :
    ∃ z ∈ codeBox ι B, codeGain τ D h z = dictionaryGain τ D h ∧
      dictionaryGain τ D h = sSup (codeGain τ D h '' codeBox ι B) := by
  have hc : Continuous (codeGain τ D h) := by
    have hh : Continuous (fun z : ι → ℝ => ((D, h), z)) := continuous_const.prodMk continuous_id
    simpa only [Function.comp_def] using (codeGain_continuous τ).comp hh
  obtain ⟨z, hz, hmax⟩ := (codeBox_compact (ι := ι) B).exists_isMaxOn
    (codeBox_nonempty hB) hc.continuousOn
  have hzero : 0 ≤ codeGain τ D h z := by
    have hz₀ : (fun _ : ι => (0 : ℝ)) ∈ codeBox ι B := fun _ _ => ⟨le_rfl, hB⟩
    have H := hmax hz₀
    change codeGain τ D h (fun _ => 0) ≤ codeGain τ D h z at H
    simpa only [codeGain_zero] using H
  have hall (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) : codeGain τ D h w ≤ codeGain τ D h z := by
    by_cases hbound : ∀ i, w i ≤ B
    · exact hmax (fun i _ => ⟨hw i, hbound i⟩)
    · push Not at hbound
      obtain ⟨i, hi⟩ := hbound
      have hsum : B < ∑ j, w j := hi.trans_le
        (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i))
      have hneg : dot h h - 2 * τ * ∑ j, w j ≤ 0 := by
        have ht := mul_lt_mul_of_pos_left hsum (show 0 < 2 * τ by positivity)
        linarith only [hh, ht]
      exact (codeGain_bound τ D h w).trans (hneg.trans hzero)
  have hEq : dictionaryGain τ D h = codeGain τ D h z := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨z, fun i => (hz i (mem_univ i)).1, rfl⟩,
      fun _ ⟨w, hw, he⟩ => he ▸ hall w hw⟩
  refine ⟨z, hz, hEq.symm, hEq.trans ?_⟩
  symm
  exact IsGreatest.csSup_eq ⟨⟨z, hz, rfl⟩, fun _ ⟨w, hw, he⟩ => he ▸ hmax hw⟩

/-- The pointwise maximum is attained for every positive penalty and input. -/
theorem dictionaryGain_attains {τ : ℝ} (hτ : 0 < τ) (D : ι → Plane) (h : Plane) :
    ∃ z : ι → ℝ, (∀ i, 0 ≤ z i) ∧ codeGain τ D h z = dictionaryGain τ D h := by
  have hh : 0 ≤ dot h h := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hτ' : 0 < 2 * τ := by positivity
  obtain ⟨z, hz, he, _⟩ := dictionaryGain_eq_compact (D := D) (h := h) hτ
    (div_nonneg hh hτ'.le) (by
      have H : 2 * τ * (dot h h / (2 * τ)) = dot h h := by field_simp
      exact H.ge)
  exact ⟨z, fun i => (hz i (mem_univ i)).1, he⟩

private theorem compactGain_continuous (τ B : ℝ) :
    Continuous (fun p : (ι → Plane) × Plane => sSup (codeGain τ p.1 p.2 '' codeBox ι B)) :=
  (codeBox_compact B).continuous_sSup (codeGain_continuous τ)

def supportSquare : Set Plane := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

private theorem compactGain_eq_on_square {τ : ℝ} (hτ : 0 < τ) (D : ι → Plane)
    {h : Plane} (hh : h ∈ supportSquare) :
    dictionaryGain τ D h = sSup (codeGain τ D h '' codeBox ι (1 / τ)) := by
  apply (dictionaryGain_eq_compact hτ (by positivity) ?_).choose_spec.2.2
  have h₁ := abs_le.mpr hh.1
  have h₂ := abs_le.mpr hh.2
  have h₁' := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₂' := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₁' h₂'
  have H : 2 * τ * (1 / τ) = 2 := by field_simp [hτ.ne']
  rw [H]
  unfold dot
  nlinarith only [h₁', h₂']

private theorem differenceExpectation_congr_Icc (s : ℝ) {f g : ℝ → ℝ}
    (h : EqOn f g (Icc (-1 : ℝ) 1)) : differenceExpectation s f = differenceExpectation s g := by
  have h₀ := h (x := 0) (by norm_num)
  unfold differenceExpectation
  rw [h₀]
  apply congrArg₂ (· + ·)
  · apply congrArg (s ^ 2 * g 0 + ·)
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    simp only [h (x := x) ⟨by linarith [hx.1], hx.2⟩]
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    simp only [h (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]

private theorem continuous_interval_unit {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    {f : X → ℝ → ℝ} (hf : Continuous f.uncurry) :
    Continuous (fun x => ∫ y in (0 : ℝ)..1, f x y) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous hf isCompact_Icc

private theorem continuous_differenceExpectation {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    (s : ℝ) {f : X → ℝ → ℝ} (hf : Continuous f.uncurry) :
    Continuous (fun x => differenceExpectation s (f x)) := by
  have hd : Continuous (fun p : X × ℝ => halfDensity s p.2) := by unfold halfDensity; fun_prop
  have hp : Continuous (Function.uncurry (fun x y => halfDensity s y * f x y)) := hd.mul hf
  have hn : Continuous (Function.uncurry (fun x y => halfDensity s y * f x (-y))) :=
    hd.mul (hf.comp (continuous_fst.prodMk continuous_snd.neg))
  unfold differenceExpectation
  exact ((continuous_const.mul (hf.comp (continuous_id.prodMk continuous_const))).add
    (continuous_interval_unit hp)).add (continuous_interval_unit hn)

/-- The original expected gain is continuous on the whole finite dictionary space. -/
theorem populationGain_continuous {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    Continuous (populationGain (ι := ι) s τ) := by
  let g := fun D : ι → Plane => fun x y : ℝ =>
    sSup (codeGain τ D (x, y) '' codeBox ι (1 / τ))
  have hEq : populationGain (ι := ι) s τ = fun D =>
      differenceExpectation s (fun x => differenceExpectation s (g D x)) := by
    funext D
    apply differenceExpectation_congr_Icc
    intro x hx
    apply differenceExpectation_congr_Icc
    intro y hy
    exact compactGain_eq_on_square hτ D ⟨hx, hy⟩
  rw [hEq]
  apply continuous_differenceExpectation (f := fun D x => differenceExpectation s (g D x))
  change Continuous (fun p : (ι → Plane) × ℝ => differenceExpectation s (g p.1 p.2))
  apply continuous_differenceExpectation (f := fun (p : (ι → Plane) × ℝ) y => g p.1 p.2 y)
  have hc : Continuous (fun p : ((ι → Plane) × ℝ) × ℝ => (p.1.1, (p.1.2, p.2))) := by fun_prop
  change Continuous (fun p : ((ι → Plane) × ℝ) × ℝ => sSup (codeGain τ p.1.1 (p.1.2, p.2) '' codeBox ι (1 / τ)))
  have H := (compactGain_continuous (ι := ι) τ (1 / τ)).comp hc
  change Continuous (fun p : ((ι → Plane) × ℝ) × ℝ => sSup (codeGain τ p.1.1 (p.1.2, p.2) '' codeBox ι (1 / τ))) at H
  exact H

private theorem unitBall_compact : IsCompact {v : Plane | dot v v ≤ 1} := by
  apply ((isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).prod (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1))).of_isClosed_subset
  · exact isClosed_le (by unfold dot; fun_prop) continuous_const
  · intro v hv
    change v.1 * v.1 + v.2 * v.2 ≤ 1 at hv
    exact ⟨⟨by nlinarith [sq_nonneg v.2, sq_nonneg (v.1 + 1)],
        by nlinarith [sq_nonneg v.2, sq_nonneg (v.1 - 1)]⟩,
      ⟨by nlinarith [sq_nonneg v.1, sq_nonneg (v.2 + 1)],
        by nlinarith [sq_nonneg v.1, sq_nonneg (v.2 - 1)]⟩⟩

/-- An optimum over the original unit-ball dictionaries exists at every
finite width and every positive penalty. -/
theorem populationGain_attains {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    ∃ D : ι → Plane, admissible D ∧ ∀ E : ι → Plane, admissible E →
      populationGain s τ E ≤ populationGain s τ D := by
  have hK : IsCompact {D : ι → Plane | admissible D} := by
    have H := isCompact_univ_pi (fun _ : ι => unitBall_compact)
    convert H using 1
    ext D
    simp [Set.mem_pi, admissible]
  have hn : ({D : ι → Plane | admissible D} : Set (ι → Plane)).Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    simp [admissible, dot]
  obtain ⟨D, hD, hm⟩ := hK.exists_isMaxOn hn (populationGain_continuous hτ s).continuousOn
  exact ⟨D, hD, fun E hE => hm hE⟩


private theorem dot_self_nonneg (v : Plane) : 0 ≤ dot v v :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private theorem planar_identity (u v : Plane) :
    dot u v ^ 2 + cross u v ^ 2 = dot u u * dot v v := by
  unfold dot cross
  ring

private theorem dot_unit_le_one {v u : Plane} (hv : unit v) (hu : dot u u ≤ 1) :
    dot v u ≤ 1 := by
  have H := planar_identity v u
  rw [hv, one_mul] at H
  nlinarith only [H, hu, sq_nonneg (dot v u - 1), sq_nonneg (cross v u)]

private theorem eq_of_unit_dot_one {v u : Plane} (hv : unit v) (hu : dot u u ≤ 1)
    (h : dot v u = 1) : u = v := by
  unfold unit at hv
  unfold dot at hv hu h
  have h₁ : (u.1 - v.1) ^ 2 = 0 := by
    nlinarith only [hv, hu, h, sq_nonneg (u.1 - v.1), sq_nonneg (u.2 - v.2)]
  have h₂ : (u.2 - v.2) ^ 2 = 0 := by
    nlinarith only [hv, hu, h, sq_nonneg (u.1 - v.1), sq_nonneg (u.2 - v.2)]
  exact Prod.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h₁)) (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h₂))

private theorem dot_reconstruction (v : Plane) (D : ι → Plane) (z : ι → ℝ) :
    dot v (reconstruction D z) = ∑ i, z i * dot v (D i) := by
  simp only [dot, reconstruction, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A missing unit direction makes the scalar oracle bound strict at every
input of that direction with norm exceeding the coding penalty. -/
theorem dictionaryGain_lt_oracle_of_missing {τ r : ℝ} {D : ι → Plane} {v : Plane}
    (hτ : 0 < τ) (hr : τ < r) (hv : unit v) (hD : admissible D) (hmiss : ∀ i, D i ≠ v) :
    dictionaryGain τ D (r • v) < (r - τ) ^ 2 := by
  obtain ⟨z, hz, he⟩ := dictionaryGain_attains hτ D (r • v)
  let p := reconstruction D z
  let a := dot v p
  have H := planar_identity v p
  rw [hv, one_mul] at H
  have hl (i : ι) : dot v (D i) < 1 :=
    lt_of_le_of_ne (dot_unit_le_one hv (hD i)) (fun h => hmiss i (eq_of_unit_dot_one hv (hD i) h))
  have hg : dictionaryGain τ D (r • v) =
      2 * r * a - dot p p - 2 * τ * ∑ i, z i := by
    rw [← he]
    change 2 * (r * v.1 * p.1 + r * v.2 * p.2) - dot p p - 2 * τ * ∑ i, z i = _
    unfold a dot
    ring
  by_cases hzpos : ∃ i, 0 < z i
  · obtain ⟨i, hi⟩ := hzpos
    have hstrict : a < ∑ i, z i := by
      unfold a p
      rw [dot_reconstruction]
      exact Finset.sum_lt_sum (fun j _ => mul_le_of_le_one_right (hz j) (hl j).le)
        ⟨i, Finset.mem_univ _, by simpa using mul_lt_mul_of_pos_left (hl i) hi⟩
    rw [hg]
    nlinarith only [H, sq_nonneg (cross v p), sq_nonneg (a - (r - τ)),
      mul_lt_mul_of_pos_left hstrict hτ]
  · push Not at hzpos
    have hz0 : z = fun _ => 0 := funext fun i => le_antisymm (hzpos i) (hz i)
    rw [← he, hz0, codeGain_zero]
    exact sq_pos_of_pos (sub_pos.mpr hr)

/-- Adding a unit atom of the input direction attains its oracle value
using only the new coefficient. -/
theorem appendedUnit_attains_oracle {τ r : ℝ} (hr : τ ≤ r)
    (D : ι → Plane) {v : Plane} (hv : unit v) :
    ∃ z : Option ι → ℝ, (∀ i, 0 ≤ z i) ∧
      codeGain τ (fun i : Option ι => i.elim v D) (r • v) z = (r - τ) ^ 2 := by
  let z : Option ι → ℝ := fun i => i.elim (r - τ) (fun _ => 0)
  refine ⟨z, fun i => by cases i <;> simp [z, sub_nonneg.mpr hr], ?_⟩
  have hp (a : ℝ) : reconstruction (fun i : Option ι => i.elim v D)
      (fun i => i.elim a (fun _ => 0)) = a • v := by
    apply Prod.ext
    · simp [reconstruction, Fintype.sum_option]
    · simp [reconstruction, Fintype.sum_option]
  have hsum : ∑ i, z i = r - τ := by simp [z, Fintype.sum_option]
  have hp' : reconstruction (fun i : Option ι => i.elim v D) z = (r - τ) • v :=
    hp (r - τ)
  simp only [codeGain, hp', hsum]
  change 2 * (r * v.1 * ((r - τ) * v.1) + r * v.2 * ((r - τ) * v.2)) -
    (((r - τ) * v.1) * ((r - τ) * v.1) + ((r - τ) * v.2) * ((r - τ) * v.2)) - 2 * τ * (r - τ) = _
  unfold unit dot at hv
  linear_combination (2 * r * (r - τ) - (r - τ) ^ 2) * hv


private theorem halfDensity_pos {s x : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 < halfDensity s x := by
  unfold halfDensity
  have H := mul_le_of_le_one_right (sub_nonneg.mpr hs'.le) hx.2
  exact mul_pos (sub_pos.mpr hs') (by linarith only [H, hs])

private theorem differenceExpectation_mono {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x ∈ Icc (-1 : ℝ) 1, f x ≤ g x) :
    differenceExpectation s f ≤ differenceExpectation s g := by
  have hD : Continuous (halfDensity s) := by unfold halfDensity; fun_prop
  have h₀ := mul_le_mul_of_nonneg_left (hle 0 (by norm_num)) (sq_nonneg s)
  have hpos : (∫ x in (0 : ℝ)..1, halfDensity s x * f x) ≤
      ∫ x in (0 : ℝ)..1, halfDensity s x * g x := by
    apply intervalIntegral.integral_mono_on zero_le_one ((hD.mul hf).intervalIntegrable _ _) ((hD.mul hg).intervalIntegrable _ _)
    intro x hx
    exact mul_le_mul_of_nonneg_left (hle x ⟨by linarith [hx.1], hx.2⟩)
      (halfDensity_pos hs hs' hx).le
  have hneg : (∫ x in (0 : ℝ)..1, halfDensity s x * f (-x)) ≤
      ∫ x in (0 : ℝ)..1, halfDensity s x * g (-x) := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((hD.mul (hf.comp continuous_neg)).intervalIntegrable _ _)
      ((hD.mul (hg.comp continuous_neg)).intervalIntegrable _ _)
    intro x hx
    exact mul_le_mul_of_nonneg_left (hle (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (halfDensity_pos hs hs' hx).le
  unfold differenceExpectation
  exact add_le_add (add_le_add h₀ hpos) hneg

private theorem differenceExpectation_lt_of_positive {s x : ℝ} (hs : 0 < s) (hs' : s < 1)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x ∈ Icc (-1 : ℝ) 1, f x ≤ g x) (hx : x ∈ Icc (0 : ℝ) 1) (hfg : f x < g x) :
    differenceExpectation s f < differenceExpectation s g := by
  have hD : Continuous (halfDensity s) := by unfold halfDensity; fun_prop
  have h₀ := mul_le_mul_of_nonneg_left (hle 0 (by norm_num)) (sq_nonneg s)
  have hpos : (∫ y in (0 : ℝ)..1, halfDensity s y * f y) <
      ∫ y in (0 : ℝ)..1, halfDensity s y * g y := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      (hD.mul hf).continuousOn (hD.mul hg).continuousOn
    · intro y hy
      have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
      exact mul_le_mul_of_nonneg_left (hle y ⟨by linarith [hy.1], hy.2⟩)
        (halfDensity_pos hs hs' hy').le
    · exact ⟨x, hx, mul_lt_mul_of_pos_left hfg (halfDensity_pos hs hs' hx)⟩
  have hneg : (∫ y in (0 : ℝ)..1, halfDensity s y * f (-y)) ≤
      ∫ y in (0 : ℝ)..1, halfDensity s y * g (-y) := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((hD.mul (hf.comp continuous_neg)).intervalIntegrable _ _)
      ((hD.mul (hg.comp continuous_neg)).intervalIntegrable _ _)
    intro y hy
    exact mul_le_mul_of_nonneg_left (hle (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      (halfDensity_pos hs hs' hy).le
  unfold differenceExpectation
  exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt h₀ hpos) hneg


private theorem differenceExpectation_reflect (s : ℝ) (f : ℝ → ℝ) :
    differenceExpectation s (fun x => f (-x)) = differenceExpectation s f := by
  simp [differenceExpectation, add_right_comm]

private theorem differenceExpectation_lt_of_point {s x : ℝ} (hs : 0 < s) (hs' : s < 1)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x ∈ Icc (-1 : ℝ) 1, f x ≤ g x) (hx : x ∈ Icc (-1 : ℝ) 1) (hfg : f x < g x) :
    differenceExpectation s f < differenceExpectation s g := by
  by_cases hx0 : 0 ≤ x
  · exact differenceExpectation_lt_of_positive hs hs' hf hg hle ⟨hx0, hx.2⟩ hfg
  · rw [← differenceExpectation_reflect s f, ← differenceExpectation_reflect s g]
    apply differenceExpectation_lt_of_positive hs hs' (hf.comp continuous_neg) (hg.comp continuous_neg)
      (fun y hy => hle (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      (x := -x) ⟨by linarith, by linarith [hx.1]⟩
    simpa only [Function.comp_apply, neg_neg] using hfg
private def getCompactGain (τ : ℝ) (D : ι → Plane) (h : Plane) : ℝ :=
  sSup (codeGain τ D h '' codeBox ι (1 / τ))

private theorem getCompactGain_continuous (τ : ℝ) (D : ι → Plane) :
    Continuous (getCompactGain τ D) := by
  have hh : Continuous (fun h : Plane => (D, h)) := continuous_const.prodMk continuous_id
  unfold getCompactGain
  have H := (compactGain_continuous (ι := ι) τ (1 / τ)).comp hh
  change Continuous (fun p : Plane => sSup (codeGain τ D p '' codeBox ι (1 / τ))) at H
  exact H

private theorem populationGain_eq_compactGain {τ : ℝ} (hτ : 0 < τ) (s : ℝ) (D : ι → Plane) :
    populationGain s τ D =
      differenceExpectation s (fun x => differenceExpectation s (fun y => getCompactGain τ D (x, y))) := by
  apply differenceExpectation_congr_Icc
  intro x hx
  apply differenceExpectation_congr_Icc
  intro y hy
  exact compactGain_eq_on_square hτ D ⟨hx, hy⟩

/-- A pointwise improvement on the input square gives a strict population
gain, provided the candidate never loses on the square. -/
theorem populationGain_strict_of_point {κ : Type*} [Fintype κ] {s τ : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hτ : 0 < τ) (D : ι → Plane) (E : κ → Plane)
    (hle : ∀ p ∈ supportSquare, dictionaryGain τ D p ≤ dictionaryGain τ E p)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hpt : dictionaryGain τ D (x, y) < dictionaryGain τ E (x, y)) :
    populationGain s τ D < populationGain s τ E := by
  rw [populationGain_eq_compactGain hτ, populationGain_eq_compactGain hτ]
  have hle' (p : Plane) (hp : p ∈ supportSquare) :
      getCompactGain τ D p ≤ getCompactGain τ E p := by
    simpa only [getCompactGain, ← compactGain_eq_on_square hτ D hp, ← compactGain_eq_on_square hτ E hp]
      using hle p hp
  have hcont (D' : ι → Plane) : Continuous (fun a =>
      differenceExpectation s (fun b => getCompactGain τ D' (a, b))) :=
    continuous_differenceExpectation s (getCompactGain_continuous τ D')
  have hcontE : Continuous (fun a =>
      differenceExpectation s (fun b => getCompactGain τ E (a, b))) :=
    continuous_differenceExpectation s (getCompactGain_continuous τ E)
  refine differenceExpectation_lt_of_point hs hs' (hcont D) hcontE ?_ hx ?_
  · exact fun a ha => differenceExpectation_mono hs hs'
      ((getCompactGain_continuous τ D).comp (continuous_const.prodMk continuous_id :
        Continuous (fun y : ℝ => (a, y))))
      ((getCompactGain_continuous τ E).comp (continuous_const.prodMk continuous_id :
        Continuous (fun y : ℝ => (a, y)))) (fun b hb => hle' (a, b) ⟨ha, hb⟩)
  · apply differenceExpectation_lt_of_point hs hs'
      ((getCompactGain_continuous τ D).comp (continuous_const.prodMk continuous_id :
        Continuous (fun y : ℝ => (x, y))))
      ((getCompactGain_continuous τ E).comp (continuous_const.prodMk continuous_id :
        Continuous (fun y : ℝ => (x, y)))) (fun b hb => hle' (x, b) ⟨hx, hb⟩) hy
    have hp : (x, y) ∈ supportSquare := ⟨hx, hy⟩
    change getCompactGain τ D (x, y) < getCompactGain τ E (x, y)
    simpa only [getCompactGain, ← compactGain_eq_on_square hτ D hp, ← compactGain_eq_on_square hτ E hp] using hpt


private theorem exists_missing_positive_direction {τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ < Real.sqrt 2) (D : ι → Plane) :
    ∃ (y r : ℝ) (v : Plane), y ∈ Icc (0 : ℝ) 1 ∧ τ < r ∧ unit v ∧
      r • v = (1, y) ∧ ∀ i, D i ≠ v := by
  classical
  let k := max 0 (τ ^ 2 - 1)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hτsq : τ ^ 2 < 2 := by
    have H := pow_lt_pow_left₀ hτ' hτ.le (by decide : 2 ≠ 0)
    linarith only [H, hsq]
  have hk : k < 1 := max_lt zero_lt_one (by linarith)
  obtain ⟨t, ht, hnot⟩ := (Set.Ioo_infinite hk).exists_notMem_finset
    (Finset.univ.image fun i : ι => ((D i).2 / (D i).1) ^ 2)
  have htp : 0 < t := (le_max_left (0 : ℝ) (τ ^ 2 - 1)).trans_lt ht.1
  let y := Real.sqrt t
  let r := Real.sqrt (1 + t)
  let v : Plane := (1 / r, y / r)
  have hy : y ^ 2 = t := Real.sq_sqrt htp.le
  have hr : r ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
  have hrp : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hrτ : τ < r := by
    have H := (le_max_right (0 : ℝ) (τ ^ 2 - 1)).trans_lt ht.1
    by_contra! H'
    have h := pow_le_pow_left₀ hrp.le H' 2
    linarith only [h, hr, H]
  refine ⟨y, r, v, ⟨Real.sqrt_nonneg _, ?_⟩, hrτ, ?_, ?_, ?_⟩
  · exact (Real.sqrt_le_iff).2 ⟨zero_le_one, by nlinarith only [ht.2]⟩
  · unfold unit dot
    change (1 / r) * (1 / r) + (y / r) * (y / r) = 1
    field_simp [hrp.ne']
    nlinarith only [hy, hr]
  · apply Prod.ext
    · change r * (1 / r) = 1
      field_simp [hrp.ne']
    · change r * (y / r) = y
      field_simp [hrp.ne']
  · intro i hi
    apply hnot
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [hi]
    change (y / r / (1 / r)) ^ 2 = t
    have H : y / r / (1 / r) = y := by field_simp [hrp.ne']
    rw [H]
    exact hy

private theorem dictionaryGain_ge_code {τ : ℝ} (hτ : 0 < τ) (D : ι → Plane) (h : Plane)
    (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) : codeGain τ D h z ≤ dictionaryGain τ D h := by
  apply le_csSup
  · apply bddAbove_def.mpr
    refine ⟨dot h h, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hn := mul_nonneg (show 0 ≤ 2 * τ by positivity)
      (Finset.sum_nonneg (s := Finset.univ) fun i _ => hw i)
    exact (codeGain_bound τ D h w).trans (sub_le_self _ hn)
  · exact ⟨z, hz, rfl⟩

private theorem appendedDictionary_gain_ge {τ : ℝ} (hτ : 0 < τ)
    (D : ι → Plane) (v h : Plane) :
    dictionaryGain τ D h ≤ dictionaryGain τ (fun i : Option ι => i.elim v D) h := by
  obtain ⟨z, hz, he⟩ := dictionaryGain_attains hτ D h
  let w : Option ι → ℝ := fun i => i.elim 0 z
  have hp : reconstruction (fun i : Option ι => i.elim v D) w = reconstruction D z := by
    apply Prod.ext
    · simp [reconstruction, w, Fintype.sum_option]
    · simp [reconstruction, w, Fintype.sum_option]
  have hsum : ∑ i, w i = ∑ i, z i := by simp [w, Fintype.sum_option]
  have hw : ∀ i, 0 ≤ w i := by intro i; cases i <;> simp [w, hz]
  rw [← he]
  have H := dictionaryGain_ge_code hτ (fun i : Option ι => i.elim v D) h w hw
  simpa only [codeGain, hp, hsum] using H

/-- Every finite admissible dictionary has a strictly better admissible
extension by one unit atom in the subcritical regime. -/
theorem populationGain_strict_extension {s τ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hτ : 0 < τ) (hτ' : τ < Real.sqrt 2) (D : ι → Plane) (hD : admissible D) :
    ∃ v : Plane, unit v ∧ admissible (fun i : Option ι => i.elim v D) ∧
      populationGain s τ D < populationGain s τ (fun i : Option ι => i.elim v D) := by
  obtain ⟨y, r, v, hy, hr, hv, hp, hmiss⟩ := exists_missing_positive_direction hτ hτ' D
  refine ⟨v, hv, ?_, ?_⟩
  · intro i
    cases i with
    | none => exact le_of_eq hv
    | some i => exact hD i
  · apply populationGain_strict_of_point hs hs' hτ D (fun i : Option ι => i.elim v D)
      (fun p _ => appendedDictionary_gain_ge hτ D v p) (x := 1) (y := y) (by norm_num) ⟨by linarith [hy.1], hy.2⟩
    rw [← hp]
    obtain ⟨w, hw, he⟩ := appendedUnit_attains_oracle hr.le D hv
    have hg := dictionaryGain_ge_code hτ (fun i : Option ι => i.elim v D) (r • v) w hw
    rw [he] at hg
    exact (dictionaryGain_lt_oracle_of_missing hτ hr hv hD hmiss).trans_le hg


private theorem codeGain_reindex {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (τ : ℝ) (D : ι → Plane) (h : Plane) (z : ι → ℝ) :
    codeGain τ (D ∘ e) h (z ∘ e) = codeGain τ D h z := by
  have hrec : reconstruction (D ∘ e) (z ∘ e) = reconstruction D z := by
    apply Prod.ext
    · exact e.sum_comp (fun i => z i * (D i).1)
    · exact e.sum_comp (fun i => z i * (D i).2)
  have hsum : ∑ i, (z ∘ e) i = ∑ i, z i := e.sum_comp z
  simp only [codeGain, hrec, hsum]

theorem dictionaryGain_reindex {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (τ : ℝ) (D : ι → Plane) (h : Plane) :
    dictionaryGain τ (D ∘ e) h = dictionaryGain τ D h := by
  unfold dictionaryGain
  congr 1
  ext g
  constructor
  · rintro ⟨w, hw, hg⟩
    let z := w ∘ e.symm
    have H : z ∘ e = w := by ext i; simp [z]
    exact ⟨z, fun i => hw (e.symm i), by rw [← codeGain_reindex e τ D h z, H, hg]⟩
  · rintro ⟨z, hz, hg⟩
    exact ⟨z ∘ e, fun i => hz (e i), by rw [codeGain_reindex, hg]⟩

theorem populationGain_reindex {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (s τ : ℝ) (D : ι → Plane) :
    populationGain s τ (D ∘ e) = populationGain s τ D := by
  unfold populationGain
  simp_rw [dictionaryGain_reindex e τ D]

/-- Deleting any atom from a maximizing dictionary strictly decreases the
population gain in the subcritical regime. -/
theorem optimalDictionary_atom_indispensable [DecidableEq ι] {s τ : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hτ : 0 < τ) (hτ' : τ < Real.sqrt 2) (D : ι → Plane)
    (hD : admissible D) (hmax : ∀ E : ι → Plane, admissible E → populationGain s τ E ≤ populationGain s τ D)
    (i : ι) :
    populationGain s τ (fun j : {j : ι // j ≠ i} => D j) < populationGain s τ D := by
  let E : {j : ι // j ≠ i} → Plane := fun j => D j
  have hE : admissible E := fun j => hD j
  obtain ⟨v, _, hv, hlt⟩ := populationGain_strict_extension hs hs' hτ hτ' E hE
  let D' : Option {j : ι // j ≠ i} → Plane := fun j => j.elim v E
  let e := Equiv.optionSubtypeNe i
  have hc : admissible (D' ∘ e.symm) := fun j => hv (e.symm j)
  have he := populationGain_reindex e.symm s τ D'
  exact hlt.trans_le (he ▸ hmax _ hc)


private theorem reconstruction_option (D : ι → Plane) (v : Plane) (a : ℝ) (z : ι → ℝ) :
    reconstruction (fun i : Option ι => i.elim v D) (fun i => i.elim a z) =
      a • v + reconstruction D z := by
  apply Prod.ext <;> simp [reconstruction, Fintype.sum_option]

private theorem codeGain_option {τ : ℝ} (D : ι → Plane) (v h : Plane) (a : ℝ) (z : ι → ℝ) :
    codeGain τ (fun i : Option ι => i.elim v D) h (fun i => i.elim a z) =
      2 * dot h (a • v + reconstruction D z) -
        dot (a • v + reconstruction D z) (a • v + reconstruction D z) -
          2 * τ * (a + ∑ i, z i) := by
  unfold codeGain
  rw [reconstruction_option, Fintype.sum_option]
  rfl
private theorem codeGain_option_zero_same {τ : ℝ} (D : ι → Plane) (v h : Plane) (z : ι → ℝ) :
    codeGain τ (fun i : Option ι => i.elim v D) h (fun i => i.elim 0 z) = codeGain τ D h z := by
  rw [codeGain_option]
  simp [codeGain]

private theorem codeGain_headChange {τ r : ℝ} (D : ι → Plane) (v h : Plane) (a : ℝ) (z : ι → ℝ) :
    codeGain τ (fun i : Option ι => i.elim v D) h (fun i => i.elim (a * r) z) =
      codeGain τ (fun i : Option ι => i.elim (r • v) D) h (fun i => i.elim a z) +
        2 * τ * (a * (1 - r)) := by
  rw [codeGain_option, codeGain_option, ← mul_smul]
  ring

private theorem codeGain_zero_head_le {τ : ℝ} (hτ : 0 ≤ τ) (D : ι → Plane) (h : Plane)
    {a : ℝ} (ha : 0 ≤ a) (z : ι → ℝ) :
    codeGain τ (fun i : Option ι => i.elim (0 : Plane) D) h (fun i => i.elim a z) ≤ codeGain τ D h z := by
  rw [codeGain_option]
  simp only [codeGain, smul_zero, zero_add]
  nlinarith only [mul_nonneg hτ ha]

private theorem codeGain_duplicate_head [DecidableEq ι] (τ : ℝ) (D : ι → Plane) (h : Plane)
    (j : ι) (a : ℝ) (z : ι → ℝ) :
    let w := fun i => z i + if i = j then a else 0
    codeGain τ (fun i : Option ι => i.elim (D j) D) h (fun i => i.elim a z) =
      codeGain τ D h w := by
  classical
  let w := fun i => z i + if i = j then a else 0
  have hsum : ∑ i, w i = a + ∑ i, z i := by
    simp [w, Finset.sum_add_distrib, add_comm]
  have hrec : reconstruction D w = a • D j + reconstruction D z := by
    apply Prod.ext
    · simp [reconstruction, w, add_mul, ite_mul, Finset.sum_add_distrib, add_comm]
    · simp [reconstruction, w, add_mul, ite_mul, Finset.sum_add_distrib, add_comm]
  change codeGain τ _ h _ = codeGain τ D h w
  rw [codeGain_option]
  simp only [codeGain, hrec, hsum]

private theorem populationGain_congr_square (s τ : ℝ) (D : ι → Plane)
    {κ : Type*} [Fintype κ] (E : κ → Plane)
    (h : EqOn (dictionaryGain τ D) (dictionaryGain τ E) supportSquare) :
    populationGain s τ D = populationGain s τ E := by
  apply differenceExpectation_congr_Icc
  intro x hx
  apply differenceExpectation_congr_Icc
  intro y hy
  exact h ⟨hx, hy⟩

private theorem exists_head_used_on_square {s τ : ℝ} (hτ : 0 < τ)
    (D : ι → Plane) (v : Plane)
    (hstrict : populationGain s τ D < populationGain s τ (fun i : Option ι => i.elim v D)) :
    ∃ p ∈ supportSquare, ∃ z : Option ι → ℝ,
      (∀ i, 0 ≤ z i) ∧ 0 < z none ∧
        codeGain τ (fun i : Option ι => i.elim v D) p z = dictionaryGain τ (fun i : Option ι => i.elim v D) p := by
  let E : Option ι → Plane := fun i : Option ι => i.elim v D
  have hp : ∃ p ∈ supportSquare, dictionaryGain τ D p < dictionaryGain τ E p := by
    by_contra! H
    apply hstrict.ne
    exact populationGain_congr_square s τ D E (fun p hp =>
      le_antisymm (appendedDictionary_gain_ge hτ D v p) (H p hp))
  obtain ⟨p, hp, hlt⟩ := hp
  obtain ⟨z, hz, he⟩ := dictionaryGain_attains hτ E p
  refine ⟨p, hp, z, hz, ?_, he⟩
  by_contra! H
  have hz0 : z none = 0 := le_antisymm H (hz none)
  have hZ : z = fun i => i.elim 0 (fun j => z (some j)) := by
    funext i; cases i <;> simp [hz0]
  change codeGain τ (fun i : Option ι => i.elim v D) p z = dictionaryGain τ E p at he
  rw [hZ, codeGain_option_zero_same] at he
  have H := dictionaryGain_ge_code hτ D p _ (fun i => hz (some i))
  rw [he] at H
  exact hlt.not_ge H

private theorem head_unit_of_optimal {s τ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hτ : 0 < τ) (D : ι → Plane) (v : Plane)
    (hD : admissible D) (hv : dot v v ≤ 1)
    (hstrict : populationGain s τ D < populationGain s τ (fun i : Option ι => i.elim v D))
    (hopt : ∀ E : Option ι → Plane, admissible E →
      populationGain s τ E ≤ populationGain s τ (fun i : Option ι => i.elim v D)) :
    unit v := by
  obtain ⟨p, hp, z, hz, hzpos, hval⟩ := exists_head_used_on_square hτ D v hstrict
  have hnonzero : dot v v ≠ 0 := by
    intro H
    have hV : v = 0 := by
      have ha : v.1 ^ 2 = 0 := by unfold dot at H; nlinarith only [H, sq_nonneg v.2]
      have hb : v.2 ^ 2 = 0 := by unfold dot at H; nlinarith only [H, sq_nonneg v.1]
      exact Prod.ext (eq_zero_of_pow_eq_zero ha) (eq_zero_of_pow_eq_zero hb)
    have hEq : EqOn (dictionaryGain τ D) (dictionaryGain τ (fun i : Option ι => i.elim v D))
        supportSquare := by
      intro q _
      apply le_antisymm (appendedDictionary_gain_ge hτ D v q)
      obtain ⟨w, hw, hW⟩ := dictionaryGain_attains hτ (fun i : Option ι => i.elim v D) q
      have hhead : w = fun i => i.elim (w none) (fun j => w (some j)) := by
        funext i; cases i <;> rfl
      rw [← hW, hV, hhead]
      exact (codeGain_zero_head_le hτ.le D q (hw none) _).trans
        (dictionaryGain_ge_code hτ D q _ (fun i => hw (some i)))
    exact hstrict.ne (populationGain_congr_square s τ D _ hEq)
  by_contra hu
  have hlt : dot v v < 1 := lt_of_le_of_ne hv hu
  let r := Real.sqrt (dot v v)
  let u : Plane := r⁻¹ • v
  have hr : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (dot_self_nonneg v) hnonzero.symm)
  have hr2 : r ^ 2 = dot v v := Real.sq_sqrt (dot_self_nonneg v)
  have hrlt : r < 1 := by
    by_contra! H
    have hh := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) H 2
    nlinarith only [hh, hr2, hlt]
  have hu' : unit u := by
    change r⁻¹ * v.1 * (r⁻¹ * v.1) + r⁻¹ * v.2 * (r⁻¹ * v.2) = 1
    field_simp [hr.ne']
    unfold dot at hr2
    nlinarith only [hr2]
  have hscale : r • u = v := by simp [u, ← mul_smul, hr.ne']
  let E : Option ι → Plane := fun i => i.elim u D
  have hE : admissible E := by
    intro i
    cases i with
    | none => exact hu'.le
    | some j => exact hD j
  have hcompare (q : Plane) (w : Option ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
      codeGain τ (fun i : Option ι => i.elim v D) q w + 2 * τ * (w none * (1 - r)) ≤
        dictionaryGain τ E q := by
    let z' : Option ι → ℝ := fun i => i.elim (w none * r) (fun j => w (some j))
    have hw' : ∀ i, 0 ≤ z' i := by
      intro i
      cases i with
      | none => exact mul_nonneg (hw none) hr.le
      | some j => exact hw (some j)
    have hW : w = fun i => i.elim (w none) (fun j => w (some j)) := by
      funext i; cases i <;> rfl
    have H := codeGain_headChange (τ := τ) (r := r) D u q (w none) (fun j => w (some j))
    rw [hscale, ← hW] at H
    exact H.symm.trans_le (dictionaryGain_ge_code hτ E q _ hw')
  have hle (q : Plane) : dictionaryGain τ (fun i : Option ι => i.elim v D) q ≤ dictionaryGain τ E q := by
    obtain ⟨w, hw, he⟩ := dictionaryGain_attains hτ (fun i : Option ι => i.elim v D) q
    have H := hcompare q w hw
    rw [he] at H
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 2 * τ)
      (mul_nonneg (hw none) (sub_nonneg.mpr hrlt.le)))).trans H
  have hgain := hcompare p z hz
  rw [hval] at hgain
  have hpt : dictionaryGain τ (fun i : Option ι => i.elim v D) p < dictionaryGain τ E p :=
    (lt_add_of_pos_right _ (mul_pos (by positivity : 0 < 2 * τ) (mul_pos hzpos (sub_pos.mpr hrlt)))).trans_le hgain
  exact (not_lt_of_ge (hopt E hE)) (populationGain_strict_of_point hs hs' hτ _ E
    (fun q _ => hle q) hp.1 hp.2 hpt)


private theorem head_distinct_of_indispensable {s τ : ℝ} (hτ : 0 < τ)
    (D : ι → Plane) (v : Plane)
    (hstrict : populationGain s τ D < populationGain s τ (fun i : Option ι => i.elim v D))
    (j : ι) : v ≠ D j := by
  classical
  intro hdup
  subst v
  apply hstrict.ne
  apply populationGain_congr_square s τ D _
  intro p _
  apply le_antisymm (appendedDictionary_gain_ge hτ D (D j) p)
  obtain ⟨w, hw, he⟩ := dictionaryGain_attains hτ (fun i : Option ι => i.elim (D j) D) p
  let z : ι → ℝ := fun i => w (some i) + if i = j then w none else 0
  have hz : ∀ i, 0 ≤ z i := by
    intro i
    refine add_nonneg (hw (some i)) ?_
    split_ifs
    · exact hw none
    · exact le_rfl
  have hg := codeGain_duplicate_head τ D p j (w none) (fun i => w (some i))
  have hW : w = fun i => i.elim (w none) (fun j => w (some j)) := by
    funext i; cases i <;> rfl
  rw [← hW] at hg
  rw [← he, hg]
  exact dictionaryGain_ge_code hτ D p z hz

/-- Every population optimizer of the original unit-ball problem is a
dictionary of distinct unit directions when the penalty is subcritical. -/
theorem optimalDictionary_distinct_unit {s τ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hτ : 0 < τ) (hτ' : τ < Real.sqrt 2) (D : ι → Plane) (hD : admissible D)
    (hmax : ∀ E : ι → Plane, admissible E → populationGain s τ E ≤ populationGain s τ D) :
    (∀ i, unit (D i)) ∧ Function.Injective D := by
  classical
  have hhead (i : ι) : unit (D i) ∧ ∀ j : {j : ι // j ≠ i}, D i ≠ D j := by
    let e := Equiv.optionSubtypeNe i
    let E : {j : ι // j ≠ i} → Plane := fun j => D j
    have hrep : D ∘ e = (fun j : Option {j : ι // j ≠ i} => j.elim (D i) E) := by
      funext j
      cases j <;> rfl
    have hEq : populationGain s τ (fun j : Option {j : ι // j ≠ i} => j.elim (D i) E) =
        populationGain s τ D := by
      rw [← hrep, populationGain_reindex]
    have hstrict := optimalDictionary_atom_indispensable hs hs' hτ hτ' D hD hmax i
    change populationGain s τ E < populationGain s τ D at hstrict
    rw [← hEq] at hstrict
    have hopt (D' : Option {j : ι // j ≠ i} → Plane) (hD' : admissible D') :
        populationGain s τ D' ≤ populationGain s τ (fun j : Option {j : ι // j ≠ i} => j.elim (D i) E) := by
      rw [hEq, ← populationGain_reindex e.symm s τ D']
      exact hmax _ (fun j => hD' (e.symm j))
    exact ⟨head_unit_of_optimal hs hs' hτ E (D i) (fun j => hD j) (hD i) hstrict hopt,
      head_distinct_of_indispensable hτ E (D i) hstrict⟩
  refine ⟨fun i => (hhead i).1, fun i j hij => ?_⟩
  by_contra hij'
  exact (hhead i).2 ⟨j, Ne.symm hij'⟩ hij

/-- Maximizing over distinct unit directions attains the same value as
maximizing over all original unit-ball dictionaries. -/
theorem populationGain_attains_distinct_unit {s τ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hτ : 0 < τ) (hτ' : τ < Real.sqrt 2) :
    ∃ D : ι → Plane, (∀ i, unit (D i)) ∧ Function.Injective D ∧
      ∀ E : ι → Plane, admissible E → populationGain s τ E ≤ populationGain s τ D := by
  obtain ⟨D, hD, hmax⟩ := populationGain_attains (ι := ι) hτ s
  obtain ⟨hu, hi⟩ := optimalDictionary_distinct_unit hs hs' hτ hτ' D hD hmax
  exact ⟨D, hu, hi, hmax⟩

end

end MAIS.O45OptimalDictionaries
#print axioms MAIS.O45OptimalDictionaries.dictionaryGain_attains
#print axioms MAIS.O45OptimalDictionaries.populationGain_continuous
#print axioms MAIS.O45OptimalDictionaries.populationGain_attains
#print axioms MAIS.O45OptimalDictionaries.dictionaryGain_lt_oracle_of_missing
#print axioms MAIS.O45OptimalDictionaries.populationGain_strict_extension
#print axioms MAIS.O45OptimalDictionaries.optimalDictionary_atom_indispensable
#print axioms MAIS.O45OptimalDictionaries.optimalDictionary_distinct_unit
#print axioms MAIS.O45OptimalDictionaries.populationGain_attains_distinct_unit
