import NLA.Statements.TR06

/-!
The two questions use identical samples and summand coordinates.
Here the numerator retains the radial derivative of every summand.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory NLA.Statements.TR06
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {dims : Fin d → ℕ}

def variation (v : Fin r → Tensor dims ℝ) :
    EuclideanSpace ℝ (Fin r × Entry dims) :=
  WithLp.toLp 2 fun ij => v ij.1 ij.2

def condition (r : ℕ) (A : Tensor dims ℝ) : ℝ≥0∞ :=
  sSup {z : ℝ≥0∞ | ∃ (f v : Fin r → Tensor dims ℝ),
    Decomposition A f ∧
    (∀ i, RankOneTangent (f i) (v i)) ∧
    (∑ i, v i) ≠ 0 ∧
    z = ENNReal.ofReal (‖variation v‖ / ‖∑ i, v i‖)}

def ordinaryIntegral (dims : Fin d → ℕ) (r : ℕ) : ℝ≥0∞ :=
  ∫⁻ A : Tensor dims ℝ, condition r A * GaussianWeight A ∂InducedVolume dims r

def InfiniteMean (dims : Fin d → ℕ) (r : ℕ) : Prop :=
  0 < Normalizer dims r ∧ Normalizer dims r < ⊤ ∧
    ordinaryIntegral dims r / Normalizer dims r = ⊤

def Target : Prop :=
  ∀ (d : ℕ) (dims : Fin d → ℕ) (r : ℕ), 3 ≤ d → (∀ j, 2 ≤ dims j) →
    2 ≤ r → GenericComplexIdentifiable dims r → InfiniteMean dims r

theorem infiniteMean_of_integral (hz : 0 < Normalizer dims r)
    (hf : Normalizer dims r < ⊤) (hi : ordinaryIntegral dims r = ⊤) :
    InfiniteMean dims r := by
  refine ⟨hz,hf,?_⟩
  rw [hi, ENNReal.top_div_of_ne_top hf.ne]

theorem condition_lower {A : Tensor dims ℝ} {f v : Fin r → Tensor dims ℝ}
    (hf : Decomposition A f) (hv : ∀ i, RankOneTangent (f i) (v i))
    (hne : (∑ i, v i) ≠ 0) :
    ENNReal.ofReal (‖variation v‖ / ‖∑ i, v i‖) ≤ condition r A :=
  le_sSup (s := {z : ℝ≥0∞ | ∃ (a w : Fin r → Tensor dims ℝ),
    Decomposition A a ∧ (∀ i, RankOneTangent (a i) (w i)) ∧ (∑ i,w i) ≠ 0 ∧
    z = ENNReal.ofReal (‖variation w‖ / ‖∑ i, w i‖)}) ⟨f,v,hf,hv,hne,rfl⟩

end RankCompetition.TR05
