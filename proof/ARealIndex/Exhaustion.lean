module

public import ARealIndex.EscapeBound
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

namespace MultiplicationBudget.ARealIndex
open Set
noncomputable section

theorem compact_exclusion (H : ℝ → ℝ → ℝ)
    (hH : Continuous (fun p : ℝ × ℝ => H p.1 p.2))
    (y₀ ε B : ℝ) (hε : 0 < ε) (hroot : ∀ y, H 0 y = 0 → y = y₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t y, |t| < δ → |y| ≤ B → H t y = 0 →
      y ∈ Ioo (y₀-ε) (y₀+ε) := by
  let K := Icc (-B) B ∩ (Ioo (y₀-ε) (y₀+ε))ᶜ
  have hK : IsCompact K := isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl
  let U : Set (ℝ × ℝ) := {p | H p.1 p.2 ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun hH continuous_const
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ U := by
    intro p hp
    have h0 : p.1 = 0 := hp.1
    have hy : p.2 ∈ K := hp.2
    change H p.1 p.2 ≠ 0
    rw [h0]
    intro hzero
    have hy0 := hroot p.2 hzero
    apply hy.2
    rw [hy0]
    constructor <;> linarith
  obtain ⟨V,W,hV,_,h0,hW,hVW⟩ := generalized_tube_lemma isCompact_singleton hK hU hsub
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hV 0 (h0 (by simp))
  refine ⟨δ,hδ,?_⟩
  intro t y ht hy hz
  by_contra hy'
  have htV : t ∈ V := hball (by simpa [Metric.mem_ball,Real.dist_eq] using ht)
  have hyW : y ∈ W := hW ⟨abs_le.mp hy,hy'⟩
  have hh : (t,y) ∈ U := hVW ⟨htV,hyW⟩
  exact hh hz

theorem cubic_unique (c b y₀ : ℝ) (hc : c ≠ 0) (hroot : 4*c*y₀^3+b=0) :
    ∀ y : ℝ, 4*c*y^3+b=0 → y=y₀ := by
  intro y hy
  have heq : (4*c)*y^3=(4*c)*y₀^3 := by linarith
  exact ((show Odd (3:ℕ) by decide).pow_injective) (mul_left_cancel₀ (by positivity : 4*c ≠ 0) heq)

-- A genuine punctured fixed-coordinate neighborhood, not merely a bounded
-- rescaled interval: there is exactly one radial zero, on either signed end.
theorem exhaust_axial (f F : ℝ → ℝ → ℝ) (A : ℝ → ℝ) (c b : ℝ)
    (hc : c ≠ 0) (hb : b ≠ 0)
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2))
    (hF : ContDiff ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2))
    (hA : Continuous A) (hA0 : A 0 ≠ 0) (hboundary : ∀ x, f x 0=x^3*A x)
    (hscale : ∀ t y, f (t*y) (t^3)=t^3*F t y)
    (hR₀ : ∀ y, radialScaled F 0 y=4*c*y^3+b)
    (hJ₀ : ∀ y, dz F 0 y=3*c*y^2) :
    ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧
      ∀ t, t ≠ 0 → |t| < δ →
        (∃! x : ℝ, |x| < a ∧ radial f x (t^3)=0) ∧
        ∀ x, |x| < a → radial f x (t^3)=0 →
          0 < c*dx (radial f) x (t^3) ∧ 0 < c*dx f x (t^3) := by
  obtain ⟨a,B,ha,hB,hbound⟩ := radial_escape_bound f A hf hA hA0 hboundary
  have hH := smooth_radial F hF
  obtain ⟨y₀,ε,δ₁,hy₀,hroot,hε,hδ₁,hlocal⟩ := local_crossing _ _ c b hc hb hH
    (smooth_partials F hF).2.continuous hR₀ hJ₀
  have hcubic : ∀ y, radialScaled F 0 y=0 → y=y₀ := by
    intro y hy
    apply cubic_unique c b y₀ hc
    · rwa [← hR₀]
    · rwa [← hR₀]
  obtain ⟨δ₂,hδ₂,hexcl⟩ := compact_exclusion _ hH.continuous y₀ ε B hε hcubic
  let C := |y₀|+ε+1
  have hC : 0 < C := by dsimp [C]; linarith [abs_nonneg y₀]
  let δ := min δ₁ (min δ₂ (min 1 (min a (a/C))))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (lt_min (by norm_num) (lt_min ha (div_pos ha hC))))
  refine ⟨a,δ,ha,hδ,?_⟩
  intro t ht htd
  have h₁ : |t| < δ₁ := lt_of_lt_of_le htd (min_le_left _ _)
  have h₂ : |t| < δ₂ := lt_of_lt_of_le (lt_of_lt_of_le htd (min_le_right _ _)) (min_le_left _ _)
  have h₃ : |t| < min 1 (min a (a/C)) :=
    lt_of_lt_of_le (lt_of_lt_of_le htd (min_le_right _ _)) (min_le_right _ _)
  have ht1 : |t| < 1 := lt_of_lt_of_le h₃ (min_le_left _ _)
  have htmin : |t| < min a (a/C) := lt_of_lt_of_le h₃ (min_le_right _ _)
  have hta : |t| < a := lt_of_lt_of_le htmin (min_le_left _ _)
  have htC : |t| < a/C := lt_of_lt_of_le htmin (min_le_right _ _)
  have hz : |t^3| < a := by
    rw [abs_pow]
    have H1 := mul_nonneg (sub_nonneg.mpr ht1.le) (sq_nonneg |t|)
    have H2 := mul_nonneg (sub_nonneg.mpr ht1.le) (abs_nonneg t)
    have H : |t|^3 ≤ |t| := by nlinarith
    exact lt_of_le_of_lt H hta
  have hs (y : ℝ) := scale_derivatives f F (hf.differentiable (by norm_num))
    (hF.differentiable (by norm_num)) hscale t y ht
  obtain ⟨⟨y,⟨hy,hzero⟩,huniq⟩,hsgn⟩ := hlocal t h₁
  have hx : |t*y| < a := by
    have hyC : |y| < C := by
      dsimp [C]; rw [abs_lt]
      constructor <;> linarith [hy.1,hy.2,le_abs_self y₀,neg_abs_le y₀]
    rw [abs_mul]
    have H := mul_lt_mul_of_pos_right htC hC
    rw [div_mul_cancel₀ _ hC.ne'] at H
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hyC.le (abs_nonneg t)) H
  have hzero' : radial f (t*y) (t^3)=0 := by rw [(hs y).1,hzero,mul_zero]
  have allroots (x : ℝ) (hxa : |x| < a) (hxzero : radial f x (t^3)=0) :
      x/t ∈ Icc (y₀-ε) (y₀+ε) ∧ radialScaled F t (x/t)=0 := by
    let v := x/t
    have hvx : t*v=x := by dsimp [v]; field_simp
    have hrv : radial f (t*v) (t^3)=0 := by rwa [hvx]
    have hvB := hbound t v ht (by rwa [hvx]) hz hrv
    rw [(hs v).1] at hrv
    have hvzero := (mul_eq_zero.mp hrv).resolve_left (pow_ne_zero _ ht)
    exact ⟨Ioo_subset_Icc_self (hexcl t v h₂ hvB hvzero),hvzero⟩
  refine ⟨⟨t*y,⟨hx,hzero'⟩,?_⟩,?_⟩
  · intro x hx'
    have H := huniq (x/t) (allroots x hx'.1 hx'.2)
    have H' := congrArg (fun u : ℝ => t*u) H
    rwa [show t*(x/t)=x by field_simp] at H'
  · intro x hxa hz'
    have H := allroots x hxa hz'
    obtain ⟨Ha,Hb⟩ := hsgn (x/t) H.1
    have hdiff : Differentiable ℝ (radialScaled F t) := by
      intro v
      have hp : DifferentiableAt ℝ (fun v : ℝ => (t,v)) v := by fun_prop
      exact (hH.differentiable (by norm_num) (t,v)).comp v hp
    have hvx : t*(x/t)=x := by field_simp
    have HR := radial_slope f _ t (x/t) ht hdiff (fun v => (hs v).1)
    have HJ := (hs (x/t)).2
    rw [hvx] at HR HJ
    rw [HR,HJ]
    constructor
    · calc
        0 < t^2*(c*dz (radialScaled F) t (x/t)) := mul_pos (sq_pos_of_ne_zero ht) Ha
        _ = _ := by ring
    · calc
        0 < t^2*(c*dz F t (x/t)) := mul_pos (sq_pos_of_ne_zero ht) Hb
        _ = _ := by ring

end
end MultiplicationBudget.ARealIndex
