module

public import MAISDecayGauge

@[expose] public section

/-! Project away repeated-cell motions before forming a tangent direction.
No inverse Gram matrix of cell indicators is required. -/
namespace MAIS.CosetSelection
noncomputable section
open MAIS.Decay Filter Topology Set Asymptotics
open scoped Classical

variable {J : Type} [Fintype J] {C : J → Cell} {r : ℝ}

theorem Balance.projection (hb : Balance C r) (hc : ∀ j, (C j).Regular) (hr : 0 < r) :
    ∃ Q : (J → ℝ) →L[ℝ] (J → ℝ), (∀ z, design C (Q z) = design C z) ∧
      ((fun p => Q (riseSq C p)) =O[𝓝 (initial C)] scale C r) := by
  obtain ⟨P,K,_,hP,_,hB⟩ := face_retraction (gauge.comp (design C))
  refine ⟨ContinuousLinearMap.id ℝ _ - P,fun z => ?_,?_⟩
  · change design C (z-P z) = _
    rw [map_sub,design_gauge hc (show gauge (design C (P z)) = 0 from hP z),sub_zero]
  · exact (IsBigO.of_bound K (Eventually.of_forall fun p =>
      hB (riseSq C p))).trans (hb.design_control hc hr)

variable (C) (Q : (J → ℝ) →L[ℝ] (J → ℝ))

def dr (p : Plane J) (j : J) := (2*p.1 j)⁻¹ * Q (riseSq C p) j

def stretch (p : Plane J) (j : J) := 1 - dr C Q p j / p.1 j

def witness (p : Plane J) : Plane J :=
  (dr C Q p,p.2.1,fun j c => (C j).d c * dr C Q p j + stretch C Q p j * residual C p j c)

omit [Fintype J] in
theorem dr_limit (hc : ∀ j, (C j).Regular) (j : J) :
    Tendsto (fun p => dr C Q p j) (𝓝 (initial C)) (𝓝 0) ∧
    Tendsto (fun p => stretch C Q p j) (𝓝 (initial C)) (𝓝 1) := by
  have ht : 0 < (initial C).1 j := mul_pos (by norm_num) ((C j).hpos (hc j).good)
  have hr : riseSq C (initial C) = 0 := by funext i; simp [riseSq]
  have hc' : ContinuousAt (fun p : Plane J => dr C Q p j) (initial C) := by
    have hcont : Continuous (riseSq C) := by unfold riseSq; fun_prop
    unfold dr
    exact ((by fun_prop : ContinuousAt (fun p : Plane J => 2*p.1 j) (initial C)).inv₀ (mul_pos (by norm_num) ht).ne').mul
      (((continuous_apply _).comp (Q.continuous.comp hcont)).continuousAt)
  have hd : dr C Q (initial C) j = 0 := by simp [dr,hr]
  have h : Tendsto (fun p => dr C Q p j) (𝓝 (initial C)) (𝓝 0) := hd ▸ hc'.tendsto
  refine ⟨h,?_⟩
  have h' := (tendsto_const_nhds (x:=(1:ℝ))).sub (h.div
    ((by fun_prop : Continuous (fun p : Plane J => p.1 j)).tendsto (initial C)) ht.ne')
  rw [zero_div,sub_zero] at h'
  convert h' using 1
  funext x
  rfl

theorem witness_delta (hc : ∀ j, (C j).Regular) (hq : ∀ z, design C (Q z) = design C z) :
    ∀ᶠ p in 𝓝 (initial C),
      blocks C (deltaEff p (witness C Q p)) = scores C p - scores C (initial C) ∧
      deviation C p p ≤ 2 * deviation C p (witness C Q p) := by
  have h : ∀ᶠ p in 𝓝 (initial C), ∀ j, 0 < p.1 j ∧ 1/2 < stretch C Q p j := by
    refine eventually_all.mpr fun j => ?_
    have hi : 0 < (initial C).1 j := mul_pos (by norm_num) ((C j).hpos (hc j).good)
    exact ((((by fun_prop : Continuous (fun p : Plane J => p.1 j)).tendsto _).eventually
      (lt_mem_nhds hi)).and ((dr_limit C Q hc j).2.eventually
        (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))))
  filter_upwards [h] with p hp
  constructor
  · have he : deltaEff p (witness C Q p) = rays C (Q (riseSq C p)) + liftError C p := by
      funext j c
      have hn := (hp j).1.ne'
      change dr C Q p j * p.2.2 j c + p.1 j * ((C j).d c * dr C Q p j +
        stretch C Q p j * residual C p j c) =
        Q (riseSq C p) j * (C j).d c + p.1 j * residual C p j c
      unfold stretch residual dr
      field_simp
      ring
    rw [he,map_add,scores_formula,← hq (riseSq C p)]
    rfl
  · unfold deviation
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_add]
    apply add_le_add
    · change 60*(p.2.1 j * p.2.1 j) ≤ 2 * (60*(p.2.1 j*p.2.1 j))
      nlinarith [sq_nonneg (p.2.1 j)]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    have he : residual C (witness C Q p) j c = stretch C Q p j * residual C p j c := by
      change (C j).d c * dr C Q p j + stretch C Q p j * residual C p j c -
        dr C Q p j * (C j).d c = _
      ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right (hp j).2.le (sq_nonneg (residual C p j c))]

variable {C Q}

theorem Balance.witness_control (hb : Balance C r) (hc : ∀ j, (C j).Regular) (hr : 0 < r)
    (hq : (fun p => Q (riseSq C p)) =O[𝓝 (initial C)] scale C r) :
    witness C Q =O[𝓝 (initial C)] scale C r := by
  have h₁ : dr C Q =O[𝓝 (initial C)] scale C r := by
    refine isBigO_pi.mpr fun j => controlled_mul (a:=(2*(initial C).1 j)⁻¹) ?_ (isBigO_pi.mp hq j)
    have hi : 0 < (initial C).1 j := mul_pos (by norm_num) ((C j).hpos (hc j).good)
    exact ((by fun_prop : Continuous (fun p : Plane J => 2*p.1 j)).tendsto _).inv₀
      (mul_pos (by norm_num) hi).ne'
  obtain ⟨hs,hw,_⟩ := hb.control hc hr
  refine h₁.prod_left (hs.prod_left (isBigO_pi.mpr fun j => isBigO_pi.mpr fun c => ?_))
  exact ((isBigO_pi.mp h₁ j).const_mul_left ((C j).d c)).add
    (controlled_mul (dr_limit C Q hc j).2 (isBigO_pi.mp (isBigO_pi.mp hw j) c))

#print axioms Balance.projection
#print axioms witness_delta
#print axioms Balance.witness_control
end
end MAIS.CosetSelection
