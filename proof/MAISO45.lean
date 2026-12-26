module

public import MAISPlanarCoding
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

/-!
# O45 finite dictionary coding and exact recovery predicates

The gain is the reduction in penalized squared loss relative to the zero code.
The two-ray formulas work at every positive penalty and include antipodal rays.
-/

open scoped BigOperators
open Finset

namespace MAIS.O45

noncomputable section

abbrev Plane := ℝ × ℝ

def dot (u v : Plane) : ℝ := u.1 * v.1 + u.2 * v.2

def cross (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

def unit (u : Plane) : Prop := dot u u = 1

private def scale (a : ℝ) (u : Plane) : Plane := (a * u.1, a * u.2)

private def blend (a b : ℝ) (u v : Plane) : Plane := scale a u + scale b v

def reconstruction {ι : Type*} [Fintype ι] (D : ι → Plane) (z : ι → ℝ) : Plane :=
  (∑ i, z i * (D i).1, ∑ i, z i * (D i).2)

def codeGain {ι : Type*} [Fintype ι] (τ : ℝ) (D : ι → Plane)
    (h : Plane) (z : ι → ℝ) : ℝ :=
  let p := reconstruction D z
  2 * dot h p - dot p p - 2 * τ * ∑ i, z i

def signedAxes : Fin 4 → Plane := ![(1, 0), (-1, 0), (0, 1), (0, -1)]

def recovers {ι : Type*} (ε : ℝ) (D : ι → Plane) : Prop :=
  ∃ f : Fin 4 → ι, Function.Injective f ∧
    ∀ e, 1 - ε ≤ dot (signedAxes e) (D (f e))

noncomputable def eligible {ι : Type*} [Fintype ι] (ε : ℝ) (D : ι → Plane)
    (e : Fin 4) : Finset ι := by
  classical
  exact univ.filter fun i => 1 - ε ≤ dot (signedAxes e) (D i)

/-- A finite Hall obstruction detects failure of injective recovery, including
the case that one dictionary ray is eligible for several source rays. -/
theorem not_recovers_iff_hall {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ℝ) (D : ι → Plane) :
    ¬ recovers ε D ↔
      ∃ A : Finset (Fin 4), A.Nonempty ∧ #(A.biUnion (eligible ε D)) < #A := by
  classical
  have H := Finset.all_card_le_biUnion_card_iff_existsInjective' (eligible ε D)
  have hR : recovers ε D ↔
      ∀ A : Finset (Fin 4), #A ≤ #(A.biUnion (eligible ε D)) := by
    rw [H]
    simp [recovers, eligible]
  rw [hR, not_forall]
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A, Finset.ne_empty_iff_nonempty.mp ?_, Nat.lt_of_not_ge hA⟩
    rintro rfl
    simp at hA
  · rintro ⟨A, _, hA⟩
    exact ⟨A, not_le.mpr hA⟩

private theorem dot_reconstruction {ι : Type*} [Fintype ι] (D : ι → Plane)
    (z : ι → ℝ) (r : Plane) :
    dot r (reconstruction D z) = ∑ i, z i * dot (D i) r := by
  simp only [dot, reconstruction, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The dictionary KKT residual conditions certify optimality against every
nonnegative coefficient vector, with a quantitative squared-distance gap. -/
theorem codeGain_sub_le {ι : Type*} [Fintype ι] {τ : ℝ} {D : ι → Plane}
    {h : Plane} {z w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hdual : ∀ i, dot (D i) (h - reconstruction D z) ≤ τ)
    (hcomp : ∀ i, z i * (dot (D i) (h - reconstruction D z) - τ) = 0) :
    codeGain τ D h w - codeGain τ D h z ≤
      -dot (reconstruction D w - reconstruction D z)
        (reconstruction D w - reconstruction D z) := by
  let r := h - reconstruction D z
  have hsum (x : ι → ℝ) :
      dot r (reconstruction D x) - τ * ∑ i, x i =
        ∑ i, x i * (dot (D i) r - τ) := by
    rw [dot_reconstruction, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hw' : dot r (reconstruction D w) - τ * ∑ i, w i ≤ 0 := by
    rw [hsum]
    exact Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hw i) (sub_nonpos.2 (hdual i))
  have hz' : dot r (reconstruction D z) - τ * ∑ i, z i = 0 := by
    rw [hsum]
    simp [r, hcomp]
  simp only [codeGain, r, dot, Prod.fst_sub, Prod.snd_sub] at hw' hz' ⊢
  nlinarith only [hw', hz']

theorem codeGain_le_of_kkt {ι : Type*} [Fintype ι] {τ : ℝ} {D : ι → Plane}
    {h : Plane} {z w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hdual : ∀ i, dot (D i) (h - reconstruction D z) ≤ τ)
    (hcomp : ∀ i, z i * (dot (D i) (h - reconstruction D z) - τ) = 0) :
    codeGain τ D h w ≤ codeGain τ D h z := by
  have H := codeGain_sub_le hw hdual hcomp
  unfold dot at H
  nlinarith only [H, sq_nonneg (reconstruction D w - reconstruction D z).1,
    sq_nonneg (reconstruction D w - reconstruction D z).2]

/-- Two coefficients and the linear KKT conditions for two unit rays. -/
def pairKKT (ρ P R a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ P - a - ρ * b ≤ 0 ∧ R - ρ * a - b ≤ 0 ∧
    a * (P - a - ρ * b) = 0 ∧ b * (R - ρ * a - b) = 0

def pairGain (ρ P R a b : ℝ) : ℝ :=
  2 * P * a + 2 * R * b - (a ^ 2 + 2 * ρ * a * b + b ^ 2)

private theorem pairKKT_zero {ρ P R : ℝ} (hP : P ≤ 0) (hR : R ≤ 0) :
    pairKKT ρ P R 0 0 := by simp [pairKKT, hP, hR]

private theorem pairKKT_left {ρ P R : ℝ} (hP : 0 ≤ P) (hR : R - ρ * P ≤ 0) :
    pairKKT ρ P R P 0 := by simpa [pairKKT] using And.intro hP hR

private theorem pairKKT_right {ρ P R : ℝ} (hP : P - ρ * R ≤ 0) (hR : 0 ≤ R) :
    pairKKT ρ P R 0 R := by simpa [pairKKT] using And.intro hR hP

private theorem pairKKT_both {ρ P R : ℝ} (hd : 0 < 1 - ρ ^ 2)
    (hP : 0 ≤ P - ρ * R) (hR : 0 ≤ R - ρ * P) :
    pairKKT ρ P R ((P - ρ * R) / (1 - ρ ^ 2)) ((R - ρ * P) / (1 - ρ ^ 2)) := by
  have heP : P - (P - ρ * R) / (1 - ρ ^ 2) -
      ρ * ((R - ρ * P) / (1 - ρ ^ 2)) = 0 := by
    field_simp
    ring
  have heR : R - ρ * ((P - ρ * R) / (1 - ρ ^ 2)) -
      (R - ρ * P) / (1 - ρ ^ 2) = 0 := by
    field_simp
    ring
  simp [pairKKT, heP, heR, div_nonneg hP hd.le, div_nonneg hR hd.le]

/-- The rational two-ray coefficient formula. The last branch has positive
denominator for nonparallel rays and is unreachable for an antipodal pair
at positive penalty. -/
def pairCode (ρ P R : ℝ) : ℝ × ℝ :=
  if P ≤ 0 ∧ R ≤ 0 then (0, 0)
  else if 0 ≤ P ∧ R - ρ * P ≤ 0 then (P, 0)
  else if 0 ≤ R ∧ P - ρ * R ≤ 0 then (0, R)
  else ((P - ρ * R) / (1 - ρ ^ 2), (R - ρ * P) / (1 - ρ ^ 2))

private theorem pairCode_kkt_of_nonparallel {ρ P R : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    pairKKT ρ P R (pairCode ρ P R).1 (pairCode ρ P R).2 := by
  unfold pairCode
  split_ifs with hz hP hR
  · exact pairKKT_zero hz.1 hz.2
  · exact pairKKT_left hP.1 hP.2
  · exact pairKKT_right hR.2 hR.1
  have hd : 0 < 1 - ρ ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hρ₂) (show 0 < 1 + ρ by linarith)]
  apply pairKKT_both hd <;> apply le_of_not_gt
  · intro hn
    have hR' : R < 0 := by
      by_contra! hp
      exact hR ⟨hp, hn.le⟩
    have hP' : 0 < P := by
      by_contra! hn'
      exact hz ⟨hn', hR'.le⟩
    have hP'' : 0 < R - ρ * P := by
      by_contra! hn'
      exact hP ⟨hP'.le, hn'⟩
    have hr : ρ < 0 := by
      by_contra! hn'
      linarith [mul_nonneg hn' hP'.le]
    have ha := mul_lt_mul_of_neg_left hn hr
    have hb := mul_pos hd (neg_pos.mpr hR')
    nlinarith only [ha, hb, hP'']
  · intro hn
    have hP' : P < 0 := by
      by_contra! hp
      exact hP ⟨hp, hn.le⟩
    have hR' : 0 < R := by
      by_contra! hn'
      exact hz ⟨hP'.le, hn'⟩
    have hR'' : 0 < P - ρ * R := by
      by_contra! hn'
      exact hR ⟨hR'.le, hn'⟩
    have hr : ρ < 0 := by
      by_contra! hn'
      linarith [mul_nonneg hn' hR'.le]
    have ha := mul_lt_mul_of_neg_left hn hr
    have hb := mul_pos hd (neg_pos.mpr hP')
    nlinarith only [ha, hb, hR'']

private theorem pairCode_kkt_of_antipodal {P R : ℝ} (h : P + R < 0) :
    pairKKT (-1) P R (pairCode (-1) P R).1 (pairCode (-1) P R).2 := by
  unfold pairCode
  split_ifs with hz hP hR
  · exact pairKKT_zero hz.1 hz.2
  · exact pairKKT_left hP.1 hP.2
  · exact pairKKT_right hR.2 hR.1
  · exfalso
    have hP' : P < 0 := lt_of_not_ge fun hp => hP ⟨hp, by linarith⟩
    have hR' : R < 0 := lt_of_not_ge fun hr => hR ⟨hr, by linarith⟩
    exact hz ⟨hP'.le, hR'.le⟩

private theorem dot_sq_add_cross_sq (u v : Plane) :
    dot u v ^ 2 + cross u v ^ 2 = dot u u * dot v v := by
  unfold dot cross
  ring

private theorem dot_unit_bounds {u v : Plane} (hu : unit u) (hv : unit v) :
    -1 ≤ dot u v ∧ dot u v ≤ 1 := by
  have H := dot_sq_add_cross_sq u v
  rw [hu, hv] at H
  constructor <;> nlinarith only [H, sq_nonneg (cross u v), sq_nonneg (dot u v + 1),
    sq_nonneg (dot u v - 1)]

private theorem antipodal_of_dot_neg_one {u v : Plane} (hu : unit u) (hv : unit v)
    (hρ : dot u v = -1) : v = -u := by
  unfold unit at hu hv
  unfold dot at hu hv hρ
  have h₀ : (v.1 + u.1) ^ 2 = 0 := by nlinarith [sq_nonneg (v.1 + u.1), sq_nonneg (v.2 + u.2)]
  have h₁ : (v.2 + u.2) ^ 2 = 0 := by nlinarith [sq_nonneg (v.1 + u.1), sq_nonneg (v.2 + u.2)]
  exact Prod.ext (by simpa using eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero h₀))
    (by simpa using eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero h₁))

private theorem eq_of_dot_one {u v : Plane} (hu : unit u) (hv : unit v)
    (hρ : dot u v = 1) : v = u := by
  unfold unit at hu hv
  unfold dot at hu hv hρ
  have h₀ : (v.1 - u.1) ^ 2 = 0 := by nlinarith [sq_nonneg (v.1 - u.1), sq_nonneg (v.2 - u.2)]
  have h₁ : (v.2 - u.2) ^ 2 = 0 := by nlinarith [sq_nonneg (v.1 - u.1), sq_nonneg (v.2 - u.2)]
  exact Prod.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h₀)) (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h₁))

/-- Closed rational formulas for the coefficients satisfy the KKT equations
for every input and every pair of distinct unit rays. -/
theorem pairCode_kkt {τ : ℝ} {u v h : Plane} (hτ : 0 < τ)
    (hu : unit u) (hv : unit v) (huv : u ≠ v) :
    let ρ := dot u v
    let P := dot u h - τ
    let R := dot v h - τ
    pairKKT ρ P R (pairCode ρ P R).1 (pairCode ρ P R).2 := by
  dsimp
  obtain ⟨hl, hr⟩ := dot_unit_bounds hu hv
  rcases hl.eq_or_lt with he | hlt
  · have hva := antipodal_of_dot_neg_one hu hv he.symm
    rw [he.symm]
    apply pairCode_kkt_of_antipodal
    rw [hva]
    simp [dot]
    linarith
  · exact pairCode_kkt_of_nonparallel hlt (hr.lt_of_ne fun h => huv (eq_of_dot_one hu hv h).symm)


private theorem dot_comm' (u v : Plane) : dot u v = dot v u := by
  unfold dot
  ring

private theorem pair_residual (u v h : Plane) (a b : ℝ) (hu : unit u) (hv : unit v) :
    let y := h - blend a b u v
    dot u y = dot u h - a - dot u v * b ∧
    dot v y = dot v h - dot u v * a - b := by
  dsimp [blend, scale, dot]
  unfold unit dot at hu hv
  constructor
  · linear_combination -a * hu
  · linear_combination -b * hv

private theorem dot_rotate (u v h : Plane) (hu : unit u) :
    dot v h = dot u v * dot u h + cross u v * cross u h := by
  unfold unit dot at hu
  unfold dot cross
  linear_combination -(v.1 * h.1 + v.2 * h.2) * hu

private theorem cross_rotate (u v h : Plane) (hv : unit v) :
    cross u h = cross u v * dot v h - dot u v * cross h v := by
  unfold unit dot at hv
  unfold dot cross
  linear_combination -(u.1 * h.2 - u.2 * h.1) * hv

private theorem dot_rotate_right (u v h : Plane) (hv : unit v) :
    dot u h = dot u v * dot v h + cross u v * cross h v := by
  unfold unit dot at hv
  unfold dot cross
  linear_combination -(u.1 * h.1 + u.2 * h.2) * hv

private theorem cross_rotate_right (u v h : Plane) (hu : unit u) :
    cross h v = cross u v * dot u h - dot u v * cross u h := by
  unfold unit dot at hu
  unfold dot cross
  linear_combination -(h.1 * v.2 - h.2 * v.1) * hu

private theorem basis_blend (u v y : Plane) (hσ : cross u v ≠ 0) :
    y = blend (cross y v / cross u v) (cross u y / cross u v) u v := by
  apply Prod.ext <;> simp only [blend, scale, Prod.fst_add, Prod.snd_add]
  · field_simp
    unfold cross
    ring
  · field_simp
    unfold cross
    ring

private theorem dot_blend_l (w u v : Plane) (A B : ℝ) :
    dot w (blend A B u v) = A * dot w u + B * dot w v := by
  simp only [dot, blend, scale, Prod.fst_add, Prod.snd_add]
  ring

private theorem blend_unit_sq (u v : Plane) (A B : ℝ) (hu : unit u) (hv : unit v) :
    dot (blend A B u v) (blend A B u v) =
      (A + B) ^ 2 + 2 * A * B * (dot u v - 1) := by
  unfold unit dot at hu hv
  simp only [dot, blend, scale, Prod.fst_add, Prod.snd_add]
  linear_combination A ^ 2 * hu + B ^ 2 * hv

private theorem transverse_nonneg {τ ρ σ U V A B a b : ℝ}
    (hτ : 0 < τ) (hρ : ρ < 1) (hσ : 0 < σ) (hU : U ≤ τ)
    (ha : a * (U - τ) = 0) (hb : b * (V - τ) = 0)
    (ha0 : a = 0 → 0 ≤ B) (hb0 : b = 0 → 0 ≤ A)
    (hV : V = ρ * U + σ * A) (hA : A = σ * V - ρ * B) : 0 ≤ A := by
  by_cases hb' : b = 0
  · exact hb0 hb'
  have hV' := sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hb')
  have hρτ := mul_lt_mul_of_pos_right hρ hτ
  by_cases ha' : a = 0
  · by_cases hρ₀ : 0 ≤ ρ
    · have hle := mul_le_mul_of_nonneg_left hU hρ₀
      by_contra! hn
      linarith only [hV, hV', hρτ, hle, mul_neg_of_pos_of_neg hσ hn]
    · rw [hV'] at hA
      nlinarith only [hA, mul_pos hσ hτ,
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hρ₀) (ha0 ha')]
  · have hU' := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left ha')
    rw [hU', hV'] at hV
    exact nonneg_of_mul_nonneg_right (by linarith) hσ

private theorem cross_pair_residual (u v h : Plane) (a b : ℝ) :
    let y := h - blend a b u v
    cross u y = cross u h - b * cross u v ∧
    cross y v = cross h v - a * cross u v := by
  simp only [cross, blend, scale, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  constructor <;> ring

private theorem short_residual_in_sector {τ : ℝ} {u v h : Plane} {a b : ℝ}
    (hτ : 0 < τ) (hu : unit u) (hv : unit v) (hσ : 0 < cross u v)
    (hh₁ : 0 ≤ cross u h) (hh₂ : 0 ≤ cross h v)
    (hk : pairKKT (dot u v) (dot u h - τ) (dot v h - τ) a b) :
    let y := h - blend a b u v
    0 ≤ cross u y ∧ 0 ≤ cross y v := by
  let y := h - blend a b u v
  obtain ⟨hdyu, hdyv⟩ := pair_residual u v h a b hu hv
  obtain ⟨hcyu, hcyv⟩ := cross_pair_residual u v h a b
  change dot u y = _ at hdyu
  change dot v y = _ at hdyv
  change cross u y = _ at hcyu
  change cross y v = _ at hcyv
  obtain ⟨_, _, hdu, hdv, ha, hb⟩ := hk
  have hρ : dot u v < 1 := by
    have H := dot_sq_add_cross_sq u v
    rw [hu, hv] at H
    nlinarith only [H, sq_pos_of_pos hσ, sq_nonneg (dot u v - 1)]
  have ha' : a * (dot u y - τ) = 0 := by rw [hdyu]; convert ha using 1; ring
  have hb' : b * (dot v y - τ) = 0 := by rw [hdyv]; convert hb using 1; ring
  have hu' : dot u y ≤ τ := by rw [hdyu]; linarith only [hdu]
  have hv' : dot v y ≤ τ := by rw [hdyv]; linarith only [hdv]
  have hcyu' (hb : b = 0) : 0 ≤ cross u y := by simpa [hcyu, hb] using hh₁
  have hcyv' (ha : a = 0) : 0 ≤ cross y v := by simpa [hcyv, ha] using hh₂
  exact ⟨transverse_nonneg hτ hρ hσ hu' ha' hb' hcyv' hcyu'
      (dot_rotate u v y hu) (cross_rotate u v y hv),
    transverse_nonneg hτ hρ hσ hv' hb' ha' hcyu' hcyv'
      (dot_rotate_right u v y hv) (cross_rotate_right u v y hu)⟩

/-- In a short sector an outside unit normal has projection bounded by
the larger projection on the two boundary rays. -/
private theorem short_sector_domination {u v y w : Plane}
    (hu : unit u) (hv : unit v) (hw : unit w) (hσ : 0 < cross u v)
    (hyu : 0 ≤ cross u y) (hyv : 0 ≤ cross y v)
    (hout : cross u w ≤ 0 ∨ cross w v ≤ 0) :
    dot w y ≤ max (dot u y) (dot v y) := by
  let A := cross y v / cross u v
  let B := cross u y / cross u v
  let C := cross w v / cross u v
  let E := cross u w / cross u v
  have hA : 0 ≤ A := div_nonneg hyv hσ.le
  have hB : 0 ≤ B := div_nonneg hyu hσ.le
  have hy : y = blend A B u v := basis_blend u v y hσ.ne'
  have he : w = blend C E u v := basis_blend u v w hσ.ne'
  have hρ := (dot_unit_bounds hu hv).2
  have hplus := (dot_unit_bounds hu hv).1
  have hsum : C + E ≤ 1 := by
    by_contra! h
    have hce : C * E ≤ 0 := by
      rcases hout with hh | hh
      · have he' : E ≤ 0 := div_nonpos_of_nonpos_of_nonneg hh hσ.le
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) he'
      · have hc : C ≤ 0 := div_nonpos_of_nonpos_of_nonneg hh hσ.le
        exact mul_nonpos_of_nonpos_of_nonneg hc (by linarith)
    have hwu := blend_unit_sq u v C E hu hv
    rw [← he, hw] at hwu
    nlinarith only [hwu, mul_nonneg_of_nonpos_of_nonpos hce (sub_nonpos.mpr hρ),
      mul_pos (sub_pos.mpr h) (show 0 < C + E + 1 by linarith)]
  have hbisection : dot w u + dot w v ≤ 1 + dot u v := by
    rw [dot_comm' w u, dot_comm' w v, he, dot_blend_l, dot_blend_l, hu, hv, dot_comm' v u]
    nlinarith only [mul_le_mul_of_nonneg_right hsum (show 0 ≤ 1 + dot u v by linarith)]
  have hwu := (dot_unit_bounds hw hu).2
  have hwv := (dot_unit_bounds hw hv).2
  rw [hy, dot_blend_l, dot_blend_l, dot_blend_l, hu, hv, dot_comm' v u]
  rcases le_or_gt B A with h | h
  · apply le_max_of_le_left
    nlinarith only [mul_nonneg hB (sub_nonneg.mpr hbisection),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hwu)]
  · apply le_max_of_le_right
    nlinarith only [mul_nonneg hA (sub_nonneg.mpr hbisection),
      mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hwv)]


/-- The closed counterclockwise sector. The sector is a union of halfplanes
when the gap exceeds a half turn. -/
def inSector (u v h : Plane) : Prop :=
  if 0 ≤ cross u v then 0 ≤ cross u h ∧ 0 ≤ cross h v
  else 0 ≤ cross u h ∨ 0 ≤ cross h v

/-- The complement of the open sector, allowing its two endpoints. -/
def outsideSector (u v w : Plane) : Prop :=
  if 0 ≤ cross u v then cross u w ≤ 0 ∨ cross w v ≤ 0
  else cross u w ≤ 0 ∧ cross w v ≤ 0

private theorem left_sector_certificate {τ : ℝ} {u v h : Plane}
    (hτ : 0 < τ) (hu : unit u) (hv : unit v) (hσ : cross u v ≤ 0)
    (hU : 0 ≤ dot u h) (hA : 0 ≤ cross u h) :
    let a := max 0 (dot u h - τ)
    pairKKT (dot u v) (dot u h - τ) (dot v h - τ) a 0 ∧
      ∀ w, unit w → cross u w ≤ 0 →
        dot w (h - blend a 0 u v) ≤ τ := by
  let a := max 0 (dot u h - τ)
  let y := h - blend a 0 u v
  obtain ⟨hU', hV'⟩ := pair_residual u v h a 0 hu hv
  obtain ⟨hA', _⟩ := cross_pair_residual u v h a 0
  change dot u y = _ at hU'
  change dot v y = _ at hV'
  change cross u y = _ at hA'
  simp only [mul_zero, sub_zero] at hU' hA'
  have hyU : 0 ≤ dot u y ∧ dot u y ≤ τ ∧ a * (dot u y - τ) = 0 := by
    by_cases hm : τ ≤ dot u h
    · rw [hU', show a = dot u h - τ from max_eq_right (sub_nonneg.mpr hm)]
      ring_nf
      exact ⟨hτ.le, le_rfl, by simp⟩
    · rw [hU', show a = 0 from max_eq_left (sub_nonpos.mpr (le_of_not_ge hm))]
      simpa using And.intro hU (le_of_not_ge hm)
  have hall (w : Plane) (hw : unit w) (hW : cross u w ≤ 0) : dot w y ≤ τ := by
    rw [dot_rotate u w y hu]
    exact (add_le_add
      (mul_le_of_le_one_left hyU.1 (dot_unit_bounds hu hw).2)
      (mul_nonpos_of_nonpos_of_nonneg hW (show 0 ≤ cross u y by rw [hA']; simpa using hA))).trans
      (by simpa using hyU.2.1)
  refine ⟨?_, hall⟩
  have hvy := hall v hv hσ
  rw [hU'] at hyU
  rw [hV'] at hvy
  exact ⟨le_max_left _ _, le_rfl, by linarith only [hyU.2.1],
    by linarith only [hvy], by change a * _ = 0; convert hyU.2.2 using 1; ring, zero_mul _⟩

private theorem right_sector_certificate {τ : ℝ} {u v h : Plane}
    (hτ : 0 < τ) (hu : unit u) (hv : unit v) (hσ : cross u v ≤ 0)
    (hV : 0 ≤ dot v h) (hB : 0 ≤ cross h v) :
    let b := max 0 (dot v h - τ)
    pairKKT (dot u v) (dot u h - τ) (dot v h - τ) 0 b ∧
      ∀ w, unit w → cross w v ≤ 0 →
        dot w (h - blend 0 b u v) ≤ τ := by
  let b := max 0 (dot v h - τ)
  let y := h - blend 0 b u v
  obtain ⟨hU', hV'⟩ := pair_residual u v h 0 b hu hv
  obtain ⟨_, hB'⟩ := cross_pair_residual u v h 0 b
  change dot u y = _ at hU'
  change dot v y = _ at hV'
  change cross y v = _ at hB'
  simp only [mul_zero, zero_mul, sub_zero] at hV' hB'
  have hyV : 0 ≤ dot v y ∧ dot v y ≤ τ ∧ b * (dot v y - τ) = 0 := by
    by_cases hm : τ ≤ dot v h
    · rw [hV', show b = dot v h - τ from max_eq_right (sub_nonneg.mpr hm)]
      ring_nf
      exact ⟨hτ.le, le_rfl, by simp⟩
    · rw [hV', show b = 0 from max_eq_left (sub_nonpos.mpr (le_of_not_ge hm))]
      simpa using And.intro hV (le_of_not_ge hm)
  have hall (w : Plane) (hw : unit w) (hW : cross w v ≤ 0) : dot w y ≤ τ := by
    rw [dot_rotate_right w v y hv]
    exact (add_le_add
      (mul_le_of_le_one_left hyV.1 (dot_unit_bounds hw hv).2)
      (mul_nonpos_of_nonpos_of_nonneg hW (hB'.symm ▸ hB))).trans
      (by simpa using hyV.2.1)
  refine ⟨?_, hall⟩
  have huy := hall u hu hσ
  rw [hV'] at hyV
  rw [hU'] at huy
  exact ⟨le_rfl, le_max_left _ _, by linarith only [huy],
    by linarith only [hyV.2.1], zero_mul _, by change b * _ = 0; convert hyV.2.2 using 1; ring⟩

private theorem long_if_other_aligned {σ ρ U V A B : ℝ}
    (hσ : σ < 0) (hA : 0 ≤ A) (hU : U < 0) (hV : 0 ≤ V)
    (hU' : U = ρ * V + σ * B) (hA' : A = σ * V - ρ * B) : 0 ≤ B := by
  by_contra! hB
  rcases le_or_gt 0 ρ with hρ | hρ
  · linarith only [hU, hU', mul_nonneg hρ hV, mul_pos_of_neg_of_neg hσ hB]
  · linarith only [hA, hA', mul_nonpos_of_nonpos_of_nonneg hσ.le hV,
      mul_pos_of_neg_of_neg hρ hB]

private theorem long_sector_certificate {τ : ℝ} {u v h : Plane}
    (hτ : 0 < τ) (hu : unit u) (hv : unit v) (hσ : cross u v < 0)
    (hh : 0 ≤ cross u h ∨ 0 ≤ cross h v) :
    ∃ a b, pairKKT (dot u v) (dot u h - τ) (dot v h - τ) a b ∧
      ∀ w, unit w → (cross u w ≤ 0 ∧ cross w v ≤ 0) →
        dot w (h - blend a b u v) ≤ τ := by
  by_cases hl : 0 ≤ dot u h ∧ 0 ≤ cross u h
  · obtain ⟨hk, hd⟩ := left_sector_certificate hτ hu hv hσ.le hl.1 hl.2
    exact ⟨_, _, hk, fun w hw hW => hd w hw hW.1⟩
  by_cases hr : 0 ≤ dot v h ∧ 0 ≤ cross h v
  · obtain ⟨hk, hd⟩ := right_sector_certificate hτ hu hv hσ.le hr.1 hr.2
    exact ⟨_, _, hk, fun w hw hW => hd w hw hW.2⟩
  have hprojections : dot u h < 0 ∧ dot v h < 0 := by
    rcases hh with hhL | hhR
    · have hul := lt_of_not_ge fun H => hl ⟨H, hhL⟩
      refine ⟨hul, lt_of_not_ge fun H => hr ⟨H, ?_⟩⟩
      exact long_if_other_aligned hσ hhL hul H
        (dot_rotate_right u v h hv) (cross_rotate u v h hv)
    · have hvr := lt_of_not_ge fun H => hr ⟨H, hhR⟩
      refine ⟨lt_of_not_ge fun H => hl ⟨H, ?_⟩, hvr⟩
      exact long_if_other_aligned hσ hhR hvr H
        (dot_rotate u v h hu) (cross_rotate_right u v h hu)
  refine ⟨0, 0, pairKKT_zero (by linarith [hprojections.1]) (by linarith [hprojections.2]), ?_⟩
  intro w _ hw
  have hW := basis_blend u v w hσ.ne
  have hd : dot w h ≤ 0 := by
    rw [dot_comm' w h, hW, dot_blend_l, dot_comm' h u, dot_comm' h v]
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg_of_nonpos hw.2 hσ.le) hprojections.1.le)
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg_of_nonpos hw.1 hσ.le) hprojections.2.le)
  have hz : blend 0 0 u v = 0 := by simp [blend, scale]
  simpa [hz] using hd.trans hτ.le

private theorem antipodal_sector_certificate {τ : ℝ} {u v h : Plane}
    (hτ : 0 < τ) (hu : unit u) (hv : unit v) (huv : u ≠ v)
    (hσ : cross u v = 0) (hh : 0 ≤ cross u h ∧ 0 ≤ cross h v) :
    ∃ a b, pairKKT (dot u v) (dot u h - τ) (dot v h - τ) a b ∧
      ∀ w, unit w → (cross u w ≤ 0 ∨ cross w v ≤ 0) →
        dot w (h - blend a b u v) ≤ τ := by
  have H := dot_sq_add_cross_sq u v
  rw [hu, hv, hσ] at H
  have H' : dot u v ^ 2 = 1 ^ 2 := by simpa using H
  have hρ : dot u v = -1 := (sq_eq_sq_iff_eq_or_eq_neg.mp H').resolve_left fun he =>
    huv (eq_of_dot_one hu hv he).symm
  have hva := antipodal_of_dot_neg_one hu hv hρ
  have hswap (w : Plane) : cross u w = cross w v := by
    rw [hva]
    simp only [cross, Prod.fst_neg, Prod.snd_neg]
    ring
  rcases le_or_gt 0 (dot u h) with hpos | hneg
  · obtain ⟨hk, hd⟩ := left_sector_certificate hτ hu hv hσ.le hpos hh.1
    exact ⟨_, _, hk, fun w hw hW => hd w hw (hW.elim id (fun H => hswap w ▸ H))⟩
  · have hpos : 0 ≤ dot v h := by rw [hva]; unfold dot at hneg ⊢; simp only [Prod.fst_neg, Prod.snd_neg]; linarith
    obtain ⟨hk, hd⟩ := right_sector_certificate hτ hu hv hσ.le hpos hh.2
    exact ⟨_, _, hk, fun w hw hW => hd w hw (hW.elim (fun H => hswap w ▸ H) id)⟩


private theorem pair_gain_le {ρ P R a b c d : ℝ}
    (hρ : 0 ≤ 1 - ρ ^ 2) (hk : pairKKT ρ P R a b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    pairGain ρ P R c d ≤ pairGain ρ P R a b := by
  obtain ⟨_, _, hP, hR, ha, hb⟩ := hk
  have hq : 0 ≤ (c - a) ^ 2 + 2 * ρ * (c - a) * (d - b) + (d - b) ^ 2 := by
    rw [show (c - a) ^ 2 + 2 * ρ * (c - a) * (d - b) + (d - b) ^ 2 =
      (c - a + ρ * (d - b)) ^ 2 + (1 - ρ ^ 2) * (d - b) ^ 2 by ring]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hρ (sq_nonneg _))
  unfold pairGain
  nlinarith only [hq, ha, hb, mul_nonpos_of_nonneg_of_nonpos hc hP,
    mul_nonpos_of_nonneg_of_nonpos hd hR]

/-- The exactly attained gain of two distinct unit directions. Its formula
uses only arithmetic and polynomial sign tests on the point and directions. -/
def twoRayGain (τ : ℝ) (u v h : Plane) : ℝ :=
  let ρ := dot u v
  let P := dot u h - τ
  let R := dot v h - τ
  let ab := pairCode ρ P R
  pairGain ρ P R ab.1 ab.2

private theorem pair_gain_eq {τ : ℝ} {u v h : Plane} {a b : ℝ}
    (hτ : 0 < τ) (hu : unit u) (hv : unit v) (huv : u ≠ v)
    (hk : pairKKT (dot u v) (dot u h - τ) (dot v h - τ) a b) :
    pairGain (dot u v) (dot u h - τ) (dot v h - τ) a b = twoRayGain τ u v h := by
  have hk' := pairCode_kkt (h := h) hτ hu hv huv
  dsimp at hk'
  have hρ : 0 ≤ 1 - dot u v ^ 2 := by
    have H := dot_sq_add_cross_sq u v
    rw [hu, hv] at H
    nlinarith only [H, sq_nonneg (cross u v)]
  exact le_antisymm (pair_gain_le hρ hk' hk.1 hk.2.1) (pair_gain_le hρ hk hk'.1 hk'.2.1)

private def twoCoefficients {ι : Type*} [DecidableEq ι] (i j : ι) (a b : ℝ)
    (k : ι) : ℝ := (if k = i then a else 0) + if k = j then b else 0

private theorem sum_twoCoefficients {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (a b : ℝ) (f : ι → ℝ) :
    ∑ k, twoCoefficients i j a b k * f k = a * f i + b * f j := by
  simp [twoCoefficients, add_mul, ite_mul, Finset.sum_add_distrib]

private theorem extend_pair_certificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ : ℝ} {D : ι → Plane} {h : Plane} {i j : ι} {a b : ℝ} (hij : i ≠ j)
    (hi : unit (D i)) (hj : unit (D j))
    (hk : pairKKT (dot (D i) (D j)) (dot (D i) h - τ) (dot (D j) h - τ) a b)
    (hall : ∀ k, dot (D k) (h - blend a b (D i) (D j)) ≤ τ) :
    let z := twoCoefficients i j a b
    (∀ k, 0 ≤ z k) ∧
      (∀ k, k ≠ i → k ≠ j → z k = 0) ∧
      (∀ w : ι → ℝ, (∀ k, 0 ≤ w k) → codeGain τ D h w ≤ codeGain τ D h z) ∧
      codeGain τ D h z = pairGain (dot (D i) (D j)) (dot (D i) h - τ) (dot (D j) h - τ) a b := by
  let z := twoCoefficients i j a b
  have hrec : reconstruction D z = blend a b (D i) (D j) := by
    simp [reconstruction, z, sum_twoCoefficients, blend, scale]
  obtain ⟨ha, hb, _, _, hca, hcb⟩ := hk
  have hdual (k : ι) : dot (D k) (h - reconstruction D z) ≤ τ := by simpa [hrec] using hall k
  have hcomp (k : ι) : z k * (dot (D k) (h - reconstruction D z) - τ) = 0 := by
    obtain ⟨heq₁, heq₂⟩ := pair_residual (D i) (D j) h a b hi hj
    change dot (D i) (h - blend a b (D i) (D j)) = _ at heq₁
    change dot (D j) (h - blend a b (D i) (D j)) = _ at heq₂
    by_cases hk₁ : k = i
    · subst k
      simp only [z, twoCoefficients, ite_true, eq_self, ite_eq_right hij, add_zero, hrec, heq₁]
      convert hca using 1
      ring
    by_cases hk₂ : k = j
    · subst k
      simp only [z, twoCoefficients, ite_true, eq_self, ite_eq_right hk₁, zero_add, hrec, heq₂]
      convert hcb using 1
      ring
    · simp [z, twoCoefficients, hk₁, hk₂]
  refine ⟨fun k => add_nonneg (by split <;> simp_all) (by split <;> simp_all),
    fun k hk₁ hk₂ => by simp [twoCoefficients, hk₁, hk₂],
    fun w hw => codeGain_le_of_kkt hw hdual hcomp, ?_⟩
  have hsum : ∑ k, z k = a + b := by
    simpa [z] using sum_twoCoefficients i j a b (fun _ => 1)
  change 2 * dot h (reconstruction D z) - dot (reconstruction D z) (reconstruction D z) -
    2 * τ * ∑ k, z k = _
  rw [hrec, hsum]
  simp only [pairGain, blend, scale, dot, Prod.fst_add, Prod.snd_add]
  unfold unit dot at hi hj
  linear_combination -(a ^ 2) * hi - b ^ 2 * hj

/-- For an adjacent pair in the cyclic order, its two-ray gain is the full
dictionary maximum on its closed sector. A maximizing code is supported
on the two endpoints. The statement includes short, large and antipodal gaps. -/
theorem adjacentSector_exact {ι : Type*} [Fintype ι] {τ : ℝ} {D : ι → Plane}
    {h : Plane} {i j : ι} (hτ : 0 < τ) (hD : ∀ k, unit (D k))
    (hij : D i ≠ D j) (hh : inSector (D i) (D j) h)
    (hadj : ∀ k, outsideSector (D i) (D j) (D k)) :
    ∃ z : ι → ℝ, (∀ k, 0 ≤ z k) ∧
      (∀ k, k ≠ i → k ≠ j → z k = 0) ∧
      codeGain τ D h z = twoRayGain τ (D i) (D j) h ∧
      ∀ w : ι → ℝ, (∀ k, 0 ≤ w k) →
        codeGain τ D h w ≤ twoRayGain τ (D i) (D j) h := by
  classical
  let u := D i
  let v := D j
  have hu : unit u := hD i
  have hv : unit v := hD j
  have hj : i ≠ j := fun he => hij (congrArg D he)
  change inSector u v h at hh
  change ∀ k, outsideSector u v (D k) at hadj
  have cert : ∃ a b, pairKKT (dot u v) (dot u h - τ) (dot v h - τ) a b ∧
      ∀ k, dot (D k) (h - blend a b u v) ≤ τ := by
    rcases lt_trichotomy (cross u v) 0 with hσ | hσ | hσ
    · have hh' : 0 ≤ cross u h ∨ 0 ≤ cross h v := by
        simpa [inSector, hσ.not_ge] using hh
      obtain ⟨a, b, hk, hd⟩ := long_sector_certificate hτ hu hv hσ hh'
      exact ⟨a, b, hk, fun k => hd (D k) (hD k) (by simpa [outsideSector, hσ.not_ge] using hadj k)⟩
    · have hh' : 0 ≤ cross u h ∧ 0 ≤ cross h v := by
        simpa [inSector, hσ.ge] using hh
      obtain ⟨a, b, hk, hd⟩ := antipodal_sector_certificate hτ hu hv hij hσ hh'
      exact ⟨a, b, hk, fun k => hd (D k) (hD k) (by simpa [outsideSector, hσ.ge] using hadj k)⟩
    · have hh' : 0 ≤ cross u h ∧ 0 ≤ cross h v := by
        simpa [inSector, hσ.le] using hh
      let a := (pairCode (dot u v) (dot u h - τ) (dot v h - τ)).1
      let b := (pairCode (dot u v) (dot u h - τ) (dot v h - τ)).2
      have hk : pairKKT (dot u v) (dot u h - τ) (dot v h - τ) a b :=
        pairCode_kkt hτ hu hv hij
      obtain ⟨hA, hB⟩ := short_residual_in_sector hτ hu hv hσ hh'.1 hh'.2 hk
      obtain ⟨hU, hV⟩ := pair_residual u v h a b hu hv
      refine ⟨a, b, hk, fun k => (short_sector_domination hu hv (hD k) hσ hA hB ?_).trans ?_⟩
      · simpa [outsideSector, hσ.le] using hadj k
      · rw [hU, hV]
        exact max_le (by have H := hk.2.2.1; linarith only [H])
          (by have H := hk.2.2.2.1; linarith only [H])
  obtain ⟨a, b, hk, hd⟩ := cert
  obtain ⟨hz, hsupport, hmax, hgain⟩ := extend_pair_certificate hj hu hv hk hd
  have he := hgain.trans (pair_gain_eq hτ hu hv hij hk)
  exact ⟨_, hz, hsupport, he, fun w hw => (hmax w hw).trans_eq he⟩


/-- The largest gain is the supremum over finite nonnegative codes. The
adjacent-sector and large-penalty theorems supply maximizing witnesses. -/
def dictionaryGain {ι : Type*} [Fintype ι] (τ : ℝ) (D : ι → Plane)
    (h : Plane) : ℝ :=
  sSup {g | ∃ z : ι → ℝ, (∀ i, 0 ≤ z i) ∧ codeGain τ D h z = g}

theorem dictionaryGain_eq_twoRayGain {ι : Type*} [Fintype ι] {τ : ℝ} {D : ι → Plane}
    {h : Plane} {i j : ι} (hτ : 0 < τ) (hD : ∀ k, unit (D k))
    (hij : D i ≠ D j) (hh : inSector (D i) (D j) h)
    (hadj : ∀ k, outsideSector (D i) (D j) (D k)) :
    dictionaryGain τ D h = twoRayGain τ (D i) (D j) h := by
  obtain ⟨z, hz, _, he, hmax⟩ := adjacentSector_exact hτ hD hij hh hadj
  apply IsGreatest.csSup_eq
  exact ⟨⟨z, hz, he⟩, fun g ⟨w, hw, hgw⟩ => hgw ▸ hmax w hw⟩

/-- Expected gain under the four-feature antipodal source, using the
difference distribution already formalized in MAIS.Planar. -/
def populationGain {ι : Type*} [Fintype ι] (s τ : ℝ) (D : ι → Plane) : ℝ :=
  MAIS.Planar.differenceExpectation s fun x =>
    MAIS.Planar.differenceExpectation s fun y => dictionaryGain τ D (x, y)

/-- The pointwise local formula can be substituted into the population
objective using any assignment of inputs to adjacent sectors. -/
theorem populationGain_eq_twoRayGain {ι : Type*} [Fintype ι] {s τ : ℝ} {D : ι → Plane}
    (hτ : 0 < τ) (hD : ∀ k, unit (D k)) (left right : Plane → ι)
    (cover : ∀ h, D (left h) ≠ D (right h) ∧ inSector (D (left h)) (D (right h)) h ∧
      ∀ k, outsideSector (D (left h)) (D (right h)) (D k)) :
    populationGain s τ D = MAIS.Planar.differenceExpectation s (fun x =>
      MAIS.Planar.differenceExpectation s (fun y =>
        twoRayGain τ (D (left (x, y))) (D (right (x, y))) (x, y))) := by
  unfold populationGain
  congr 1
  funext x
  congr 1
  funext y
  obtain ⟨hne, hs, ha⟩ := cover (x, y)
  exact dictionaryGain_eq_twoRayGain hτ hD hne hs ha

/-- Counting the eligible dictionary atoms for a set of source directions
uses a single indicator per atom, even if several directions qualify. -/
theorem eligible_biUnion_eq_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ℝ) (D : ι → Plane) (A : Finset (Fin 4)) :
    A.biUnion (eligible ε D) =
      univ.filter (fun i => ∃ e ∈ A, 1 - ε ≤ dot (signedAxes e) (D i)) := by
  ext i
  simp [eligible]

def admissible {ι : Type*} (D : ι → Plane) : Prop := ∀ i, dot (D i) (D i) ≤ 1

/-- Recovery of every population optimizer is a test for the actual
attainment of the best value by a dictionary with a Hall obstruction. -/
theorem population_optimal_recovery_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s τ ε best : ℝ} (hbest : IsGreatest (populationGain s τ '' {D : ι → Plane | admissible D}) best) :
    (∀ D : ι → Plane, admissible D →
      (∀ E : ι → Plane, admissible E → populationGain s τ E ≤ populationGain s τ D) →
        recovers ε D) ↔
    ¬ ∃ D : ι → Plane, admissible D ∧ populationGain s τ D = best ∧
      ∃ A : Finset (Fin 4), A.Nonempty ∧ #(A.biUnion (eligible ε D)) < #A := by
  constructor
  · intro hgood ⟨D, hD, hval, hHall⟩
    have hoptimal (E : ι → Plane) (hE : admissible E) :
        populationGain s τ E ≤ populationGain s τ D := by
      rw [hval]
      exact hbest.2 ⟨E, hE, rfl⟩
    exact ((not_recovers_iff_hall ε D).2 hHall) (hgood D hD hoptimal)
  · intro hgood D hD hoptimal
    obtain ⟨E, hE, he⟩ := hbest.1
    by_contra hh
    apply hgood
    have hval : populationGain s τ D = best :=
      le_antisymm (hbest.2 ⟨D, hD, rfl⟩) (he ▸ hoptimal E hE)
    exact ⟨D, hD, hval, (not_recovers_iff_hall ε D).1 hh⟩

/-- From the square support and the unit-ball constraints, all gains vanish
at and above the critical penalty. -/
theorem dictionaryGain_zero_of_large_penalty {ι : Type*} [Fintype ι]
    {τ : ℝ} {D : ι → Plane} {h : Plane} (hτ : Real.sqrt 2 ≤ τ) (hD : admissible D)
    (h₁ : h.1 ^ 2 ≤ 1) (h₂ : h.2 ^ 2 ≤ 1) :
    dictionaryGain τ D h = 0 := by
  have hz : reconstruction D (fun _ => 0) = 0 := by simp [reconstruction]
  have hg : codeGain τ D h (fun _ => 0) = 0 := by simp [codeGain, hz, dot]
  have hdual (i : ι) : dot (D i) (h - reconstruction D (fun _ => 0)) ≤ τ := by
    rw [hz, sub_zero]
    have hh : 0 ≤ dot h h := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hh' : dot h h ≤ 2 := by unfold dot; nlinarith only [h₁, h₂]
    have hb := mul_le_mul (hD i) hh' hh zero_le_one
    have hc := dot_sq_add_cross_sq (D i) h
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hn : dot (D i) h ≤ Real.sqrt 2 := by
      by_contra! H
      have hpos := add_pos_of_pos_of_nonneg (Real.sqrt_nonneg 2 |>.trans_lt H) (Real.sqrt_nonneg 2)
      nlinarith only [hb, hc, hs, sq_nonneg (cross (D i) h), mul_pos (sub_pos.mpr H) hpos]
    exact hn.trans hτ
  have hg' {z : ι → ℝ} (hnonneg : ∀ i, 0 ≤ z i) : codeGain τ D h z ≤ 0 := by
    simpa [hg] using codeGain_le_of_kkt hnonneg hdual (fun _ => zero_mul _)
  exact IsGreatest.csSup_eq ⟨⟨fun _ => 0, fun _ => le_rfl, hg⟩,
    fun g ⟨w, hw, he⟩ => he ▸ hg' hw⟩

open scoped Interval in
private theorem differenceExpectation_zero_on_squareCoordinate {s : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t, t ^ 2 ≤ 1 → f t = 0) : MAIS.Planar.differenceExpectation s f = 0 := by
  unfold MAIS.Planar.differenceExpectation
  have hz (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
      (∫ t in (0 : ℝ)..1, MAIS.Planar.halfDensity s t * f (sgn * t)) = 0 := by
    trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have ht' : t ^ 2 ≤ 1 := by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2), ht.2]
      change MAIS.Planar.halfDensity s t * f (sgn * t) = 0
      rw [hf (sgn * t) (by simpa [mul_pow, hsgn] using ht'), mul_zero]
    · simp
  rw [hf 0 (by norm_num)]
  have hp := hz 1 (by norm_num)
  have hn := hz (-1) (by norm_num)
  simp only [one_mul] at hp
  simp only [neg_one_mul] at hn
  simp [hp, hn]

theorem populationGain_zero_of_large_penalty {ι : Type*} [Fintype ι]
    {s τ : ℝ} {D : ι → Plane} (hτ : Real.sqrt 2 ≤ τ) (hD : admissible D) :
    populationGain s τ D = 0 := by
  unfold populationGain
  exact differenceExpectation_zero_on_squareCoordinate (fun x hx =>
    differenceExpectation_zero_on_squareCoordinate (fun y hy => dictionaryGain_zero_of_large_penalty
      (h := (x, y)) hτ hD hx hy))

/-- At and above the critical penalty the zero dictionary is an admissible
optimizer and fails recovery throughout the requested tolerance range. -/
theorem largePenalty_nonrecovering_optimum {ι : Type*} [Fintype ι] {s τ ε : ℝ}
    (hτ : Real.sqrt 2 ≤ τ) (hε : ε < 1) :
    admissible (fun _ : ι => 0) ∧
      (∀ D : ι → Plane, admissible D → populationGain s τ D ≤ populationGain s τ (fun _ : ι => 0)) ∧
      ¬ recovers ε (fun _ : ι => 0) := by
  have hzero : admissible (fun _ : ι => 0) := by simp [admissible, dot]
  refine ⟨hzero, fun D hD => ?_, ?_⟩
  · rw [populationGain_zero_of_large_penalty hτ hD, populationGain_zero_of_large_penalty hτ hzero]
  · rintro ⟨_, _, h⟩
    have hf := h 0
    simp only [dot, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at hf
    linarith


/-- The gain of a scalar interpreter with nonnegative coefficients. -/
def scalarCodeGain {ι : Type*} [Fintype ι] (τ : ℝ) (D : ι → ℝ) (h : ℝ)
    (z : ι → ℝ) : ℝ :=
  let p := ∑ i, z i * D i
  2 * h * p - p ^ 2 - 2 * τ * ∑ i, z i

/-- The scalar oracle bound for every width and every unit-ball dictionary. -/
theorem scalarCodeGain_le_oracle {ι : Type*} [Fintype ι] {τ h : ℝ} {D z : ι → ℝ}
    (hτ : 0 ≤ τ) (hD : ∀ i, |D i| ≤ 1) (hz : ∀ i, 0 ≤ z i) :
    scalarCodeGain τ D h z ≤ (max 0 (|h| - τ)) ^ 2 := by
  let p := ∑ i, z i * D i
  have hp : |p| ≤ ∑ i, z i := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, abs_of_nonneg (hz i)]
    exact mul_le_of_le_one_right (hz i) (hD i)
  have hdot : h * p ≤ |h| * |p| := by rw [← abs_mul]; exact le_abs_self _
  have hs := mul_le_mul_of_nonneg_left hp hτ
  have hsq : |p| ^ 2 = p ^ 2 := sq_abs _
  calc
    scalarCodeGain τ D h z ≤ MAIS.Planar.coefficientGain (|h| - τ) |p| := by
      change 2 * h * p - p ^ 2 - 2 * τ * ∑ i, z i ≤ _
      unfold MAIS.Planar.coefficientGain
      linarith only [hdot, hs, hsq]
    _ ≤ _ := (MAIS.Planar.coefficientGain_max _).1 _ (abs_nonneg _)

/-- A sign-aligned unit atom attains the scalar oracle. The same atom also
attains the oracle on opposite-sign inputs of magnitude at most τ. -/
theorem scalar_one_atom_attains_oracle {ι : Type*} [Fintype ι]
    {τ h s : ℝ} {D : ι → ℝ} (i : ι) (hs : s ^ 2 = 1)
    (hD : D i = s) (hsmall : -τ ≤ s * h) :
    ∃ z : ι → ℝ, (∀ k, 0 ≤ z k) ∧ (∀ k, k ≠ i → z k = 0) ∧
      scalarCodeGain τ D h z = (max 0 (|h| - τ)) ^ 2 := by
  classical
  let b := max 0 (s * h - τ)
  let z : ι → ℝ := fun k => if k = i then b else 0
  refine ⟨z, fun k => by by_cases hk : k = i <;> simp [z, hk, b], ?_, ?_⟩
  · intro k hk
    simp [z, hk]
  have hp : ∑ k, z k * D k = b * s := by simp [z, ite_mul, hD]
  have hb : ∑ k, z k = b := by simp [z]
  have hgain : scalarCodeGain τ D h z = MAIS.Planar.coefficientGain (s * h - τ) b := by
    unfold scalarCodeGain MAIS.Planar.coefficientGain
    rw [hp, hb]
    linear_combination -(b ^ 2) * hs
  have hsabs : |s| = 1 := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hs : s ^ 2 = (1 : ℝ) ^ 2)) with rfl | rfl
    · simp
    · norm_num
  have hmul : |s * h| = |h| := by rw [abs_mul, hsabs, one_mul]
  rw [hgain, (MAIS.Planar.coefficientGain_max _).2]
  by_cases hsgn : 0 ≤ s * h
  · rw [← hmul, abs_of_nonneg hsgn]
  · have hneg : s * h ≤ 0 := le_of_not_ge hsgn
    rw [← hmul, abs_of_nonpos hneg, max_eq_left (by linarith : s * h - τ ≤ 0),
      max_eq_left (by linarith : -(s * h) - τ ≤ 0)]

/-- A unit atom of sign s reaches the oracle throughout the input square
when one trained column aligns with s and the other contributes at most τ
in the opposite direction. -/
theorem scalar_mixed_one_atom_optimal {ι : Type*} [Fintype ι] {τ s w₁ w₂ x y : ℝ}
    {D : ι → ℝ} (i : ι) (hτ : 0 ≤ τ) (hs : s ^ 2 = 1) (hD : D i = s)
    (hstrong : 0 ≤ s * w₁) (hweak : -τ ≤ s * w₂)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    ∃ z : ι → ℝ, (∀ k, 0 ≤ z k) ∧ (∀ k, k ≠ i → z k = 0) ∧
      ∀ (E w : ι → ℝ), (∀ k, |E k| ≤ 1) → (∀ k, 0 ≤ w k) →
        scalarCodeGain τ E (w₁ * x + w₂ * y) w ≤
          scalarCodeGain τ D (w₁ * x + w₂ * y) z := by
  have hbnd : -τ ≤ s * (w₁ * x + w₂ * y) := by
    nlinarith only [mul_nonneg hstrong hx, mul_nonneg (show 0 ≤ s * w₂ + τ by linarith) hy,
      mul_le_mul_of_nonneg_left hy' hτ]
  obtain ⟨z, hz, hsupp, hbest⟩ := scalar_one_atom_attains_oracle i hs hD hbnd
  exact ⟨z, hz, hsupp, fun E w hE hw => (scalarCodeGain_le_oracle hτ hE hw).trans_eq hbest.symm⟩

/-- Zero padding gives a one-atom dictionary with no injective recovery
of two scalar source directions at any tolerance strictly below one. -/
theorem scalar_padded_dictionary_fails {ι : Type*} [DecidableEq ι]
    (i : ι) (s : ℝ) (source : Fin 2 → ℝ) {ε : ℝ} (hε : ε < 1) :
    ¬ ∃ f : Fin 2 → ι, Function.Injective f ∧
      ∀ e, 1 - ε ≤ source e * (if f e = i then s else 0) := by
  rintro ⟨f, hfinj, hf⟩
  have h (e : Fin 2) : f e = i := by
    by_contra! hne
    have H := hf e
    simp [hne] at H
    linarith
  have he : (0 : Fin 2) = 1 := hfinj ((h 0).trans (h 1).symm)
  exact (by decide : (0 : Fin 2) ≠ 1) he

end

end MAIS.O45

#print axioms MAIS.O45.codeGain_le_of_kkt
#print axioms MAIS.O45.pairCode_kkt
#print axioms MAIS.O45.adjacentSector_exact
#print axioms MAIS.O45.populationGain_eq_twoRayGain
#print axioms MAIS.O45.not_recovers_iff_hall
#print axioms MAIS.O45.population_optimal_recovery_iff
#print axioms MAIS.O45.largePenalty_nonrecovering_optimum
#print axioms MAIS.O45.scalarCodeGain_le_oracle
#print axioms MAIS.O45.scalar_one_atom_attains_oracle
#print axioms MAIS.O45.scalar_mixed_one_atom_optimal
#print axioms MAIS.O45.scalar_padded_dictionary_fails
