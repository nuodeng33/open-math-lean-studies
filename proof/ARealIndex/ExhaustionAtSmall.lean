module

public import ARealIndex.CompactExclusionAt
public import ARealIndex.SphereScaleLimits
public import ARealIndex.RadialSlopeAt

@[expose] public section
namespace MultiplicationBudget.ARealIndex
open Set Filter Topology
noncomputable section

theorem exhaust_axial_at_small (f F : ℝ → ℝ → ℝ) (c b : ℝ)
    (hc : c ≠ 0) (hb : b ≠ 0)
    (a₀ : ℝ) (ha₀ : 0<a₀)
    (hescape : ∃ a B : ℝ, 0<a ∧ 0<B ∧ ∀ t y : ℝ, t≠0 → |t*y|<a → |t^3|<a →
      radial f (t*y) (t^3)=0 → |y|≤B)
    (hF : ∀ y : ℝ, ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (0,y))
    (hSmooth : ∀ t y, |t*y|<a₀ → |t^3|<a₀ →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (t,y))
    (hscale : ∀ t y, t≠0 → |t*y|<a₀ → |t^3|<a₀ →
      radial f (t*y) (t^3)=t^3*radialScaled F t y ∧ dx f (t*y) (t^3)=t^2*dz F t y)
    (hR₀ : ∀ y, radialScaled F 0 y=4*c*y^3+b)
    (hJ₀ : ∀ y, dz F 0 y=3*c*y^2) :
    ∃ a δ : ℝ, 0 < a ∧ a≤a₀ ∧ 0 < δ ∧
      ∀ t, t ≠ 0 → |t| < δ →
        (∃! x : ℝ, |x| < a ∧ radial f x (t^3)=0) ∧
        ∀ x, |x| < a → radial f x (t^3)=0 →
          0 < c*dx (radial f) x (t^3) ∧ 0 < c*dx f x (t^3) := by
  obtain ⟨a₁,B,ha₁,hB,hbound₁⟩ := hescape
  let a := min a₀ a₁
  have ha : 0<a := lt_min ha₀ ha₁
  have hbound (t y : ℝ) (ht : t≠0) (hx : |t*y|<a) (hz : |t^3|<a)
      (hzero : radial f (t*y) (t^3)=0) : |y|≤B :=
    hbound₁ t y ht (hx.trans_le (min_le_right _ _)) (hz.trans_le (min_le_right _ _)) hzero
  have hH (y : ℝ) : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => radialScaled F q.1 q.2) (0,y) :=
    Sphere.scaled_radial_smooth_at F _ (hF y)
  obtain ⟨y₀,ε,δ₁,hy₀,hroot,hε,hδ₁,hlocal⟩ := local_crossing_at _ _ c b hc hb hH
    (fun y => (smooth_partials_at F _ (hF y)).2.continuousAt) hR₀ hJ₀
  have hcubic : ∀ y, radialScaled F 0 y=0 → y=y₀ := by
    intro y hy
    apply cubic_unique c b y₀ hc
    · rwa [← hR₀]
    · rwa [← hR₀]
  obtain ⟨δ₂,hδ₂,hexcl⟩ := compact_exclusion_at _ (fun y => (hH y).continuousAt) y₀ ε B hε hcubic
  let C := |y₀|+ε+1
  have hC : 0 < C := by dsimp [C]; linarith [abs_nonneg y₀]
  let δ := min δ₁ (min δ₂ (min 1 (min a (a/C))))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (lt_min (by norm_num) (lt_min ha (div_pos ha hC))))
  refine ⟨a,δ,ha,min_le_left _ _,hδ,?_⟩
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
  have hs (y : ℝ) (hy : |t*y|<a) := hscale t y ht
    (hy.trans_le (min_le_left _ _)) (hz.trans_le (min_le_left _ _))
  obtain ⟨⟨y,⟨hy,hzero⟩,huniq⟩,hsgn⟩ := hlocal t h₁
  have hx : |t*y| < a := by
    have hyC : |y| < C := by
      dsimp [C]; rw [abs_lt]
      constructor <;> linarith [hy.1,hy.2,le_abs_self y₀,neg_abs_le y₀]
    rw [abs_mul]
    have H := mul_lt_mul_of_pos_right htC hC
    rw [div_mul_cancel₀ _ hC.ne'] at H
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hyC.le (abs_nonneg t)) H
  have hzero' : radial f (t*y) (t^3)=0 := by rw [(hs y hx).1,hzero,mul_zero]
  have allroots (x : ℝ) (hxa : |x| < a) (hxzero : radial f x (t^3)=0) :
      x/t ∈ Icc (y₀-ε) (y₀+ε) ∧ radialScaled F t (x/t)=0 := by
    let v := x/t
    have hvx : t*v=x := by dsimp [v]; field_simp
    have hrv : radial f (t*v) (t^3)=0 := by rwa [hvx]
    have hvB := hbound t v ht (by rwa [hvx]) hz hrv
    rw [(hs v (by rwa [hvx])).1] at hrv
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
    have hvx : t*(x/t)=x := by field_simp
    have hxa₀ := hxa.trans_le (min_le_left a₀ a₁)
    have hxa' : |t*(x/t)|<a₀ := by rwa [hvx]
    have hz₀ := hz.trans_le (min_le_left a₀ a₁)
    have hdiff : DifferentiableAt ℝ (radialScaled F t) (x/t) := by
      have hp : DifferentiableAt ℝ (fun v : ℝ => (t,v)) (x/t) := by fun_prop
      exact ((Sphere.scaled_radial_smooth_at F _ (hSmooth t (x/t) hxa' hz₀)).differentiableAt (by norm_num)).comp (x/t) hp
    have he : ∀ᶠ v in 𝓝 (x/t), |t*v|<a₀ :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const hxa'
    have hs' : (fun v => radial f (t*v) (t^3)) =ᶠ[𝓝 (x/t)] (fun v => t^3*radialScaled F t v) :=
      he.mono (fun v hv => (hscale t v ht hv hz₀).1)
    have HR := radial_slope_at f _ t (x/t) ht hdiff hs'
    have HJ := (hscale t (x/t) ht hxa' hz₀).2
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
