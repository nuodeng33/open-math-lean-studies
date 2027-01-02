module

public import LogRank.FoldFit
public import LogRank.FoldEarly
public import LogRank.Fold

/-! Two simultaneous estimates for the raw square read, including a charge for the angle of the selected direction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}
    {x : X} {K m n h l W a N t : ℕ}


open Drift (coefficient regularizer)
open Square.Fast
open Square.Fast.DoubleMark (boost boost_short boost_mass boost_energy)
variable {ρ δ ε θ α R t₀ η : ℝ} {a₀ : ℕ → ℝ} {f : Key Z d → ℝ} {v : Key Z n → ℝ}
    {s : ℕ} {H₀ B₀ : Op Z h}

def arm (K h : ℕ) (ρ ε R M : ℝ) :=
  min (2 * (R^2 * ((h:ℝ)+1)))
    (regularizer K * ((opticScale h)^2 * M) +
      2 * ((R*ε)^2 + (opticScale h*R)^2 * (2*(1-ρ))))

def core (p : h ≤ n) (w : Z → ℕ) (W : ℕ) (a₀ : ℕ → ℝ) (v : Key Z n → ℝ) :=
  truncate p (low w W (attenuate (a₀ ∘ w) v))

theorem Tested.zero {F : Matrix (Key Z d) H ℝ}
    (ht : Tested w G z x f θ D K j ρ F)
    (A : Matrix (Key Z d) L ℝ) (ha : Contractive A)
    (hp : ∀ i, A.col i ∈ pos w G (D • z) x)
    (hs : s ≤ j) (hsD : (s:ℝ) ≤ D) :
    en (read A (concat f f + θ • f) s) ≤ coefficient K d j * (2 * Angle.mass A) := by
  have hz : Cost (0 : Matrix H L ℝ) 0 := by intro v; simp [en]
  simpa [Angle.mass_sum] using ht L A ha hp s hs hsD 0 0 le_rfl hz

theorem Tested.discount (p : h ≤ d) (hd : d ≤ n) (hD : d+d ≤ n)
    (hG : G ≤ W) (ha : ∀ i, 1 ≤ a₀ i) (hc : 1 ≤ α)
    (hr : TraceCap.Scaled (a₀ ∘ w) w W h n ε)
    (hv : v ∈ broad w (2*W) (lens a₀ w (α • (D • z))) x) (hn : en v ≤ 1)
    (ht : Tested w G z x f θ D K j ρ ((optic p (p.trans hd) W ha hc).act w v))
    (hs : s ≤ j) (hsD : (s:ℝ) ≤ D)
    (hH : Contractive H₀) (he : hankel (core (p.trans hd) w W a₀ v) * B₀ = H₀)
    (hb : Cost B₀ (R^2)) {M : ℝ} (hM : Angle.mass B₀ ≤ M) :
    let Y := expandProbe p (F₀ w W (α • (D • z)) x) H₀
    en (read (boost α Y) (concat f f + θ • f) s) ≤
      coefficient K d j * arm K h ρ ε R M := by
  intro Y
  have hp (i) : Y.col i ∈ pos w G (α • (D • z)) x := by
    apply pos_mono w _ _ _ hG
    unfold Y expandProbe
    rw [Matrix.mul_assoc,Matrix.mul_assoc]
    exact F₀_mem w _ _ _ _
  have h₀ (i) : Y (empty Z d) i = 0 := (hp i).2
  have hu : Moment.Contractive (boost α Y) :=
    boost_short hc (expandProbe_short p (F₀_short w _ _ x) hH) h₀
  have hq (i) : (boost α Y).col i ∈ pos w G (D • z) x :=
    Submodule.smul_mem _ α (damp_pos w G _ x (zero_lt_one.trans_le hc).ne' (hp i))
  rw [arm,mul_min_of_nonneg _ _ (coefficient_nn K d j)]
  refine le_min ((ht.zero _ hu hq hs hsD).trans ?_) ?_
  · have hpr : Probe (core (p.trans hd) w W a₀ v) R H₀ := ⟨hH,B₀,he,hb⟩
    have he' := (truncate_en _ (p.trans hd)).trans
      ((low_short w W _).trans ((attenuate_en hr.1 v).trans hn))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((boost_mass hc h₀).trans ((expandProbe_mass p (F₀_short w _ _ x) H₀).trans
        (hpr.mass he'))) zero_le_two) (coefficient_nn K d j)
  apply (ht _ _ hu hq s hs hsD _ _ (sq_nonneg _) (opticRight_cost p hb)).trans
  have h₁ : Angle.mass (opticRight p B₀) ≤ (opticScale h)^2 * M :=
    (opticRight_mass p B₀).trans (mul_le_mul_of_nonneg_left hM (sq_nonneg _))
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by unfold regularizer; positivity))
    (mul_le_mul_of_nonneg_left (add_le_add
      (optic_scaled p hd hD ha hc hr hv hn he hb) le_rfl) zero_le_two)) (coefficient_nn K d j)

end LogRank.Fold
