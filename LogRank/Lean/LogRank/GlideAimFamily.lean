module

public import LogRank.GlideAimSelect

/-! No linear parameterization is needed for the prescribed synthesis maps or the later matrices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.GlideAim

open Finset Real Matrix Jet Moment
open scoped Classical
variable {d a E f r t u k : ℕ}

open Sieve (Covered colRank charge cutScale)

variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
    {F : Y → Matrix H J ℝ} {G : Y → Matrix H I ℝ} {B : Y → Matrix H L ℝ}
    {Q : Matrix Z (H × L) ℝ} {U V T : Finset Y}

/-- The population and detector depend only on the given synthesis maps.
The resulting half of the population may depend on the later test and matrix list. -/
theorem nonlinear (F : Y → Matrix H J ℝ) (a : ℕ)
    (hR : Budget d E f u t k) (hT : T.Nonempty) (hF : ∀ i, Angle.mass (F i) ≤ 1)
    (hc : colRank F ≤ u^E) :
    ∃ U ⊆ T, ∃ R : Matrix H H ℝ,
      U.Nonempty ∧ Angle.mass R ≤ 1 ∧
      log ((T.card:ℝ) / U.card) ≤ charge t d a * log ((colRank F:ℝ)^2 + 1) ∧
      ∀ (L K : Type) [Fintype L] [Fintype K],
      ∀ (Q : Matrix K (H × L) ℝ) (B : Y → Matrix H L ℝ), Contractive Q →
      Right Q B U (colRank F) d t (u^f) →
      ∀ b : Y → K → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (B i) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((t:ℝ)^(2*d+2*a+30))⁻¹) →
      U.card ≤ 2 * (safe U F B t d a k).card := by
  obtain ⟨G,hg,hr⟩ := compress F
  have hG (i : Y) : Angle.mass (G i) ≤ 1 := by
    rw [Angle.mass,hg]
    exact hF i
  obtain ⟨U,hs,hc',h⟩ := rank_regular (b := fun i => flat (G i)) (fee_gt hR a) hT
    (fun i => (flat_mass _).trans_le (hG i)) hr
  obtain ⟨C,hf⟩ := frame_for h.1 hG
  refine ⟨U,hs,C,h.1,hf.budget,?_,?_⟩
  · simpa only [Nat.cast_pow] using hc'
  intro L K _ _ Q B hQ hright b hb he hp
  refine select hR h hg hc hQ hright hb he ?_
  intro w hw
  rw [← hf.measured Q w]
  exact hp w hw

theorem Escape.level {F : Matrix H J ℝ} {B : Matrix H L ℝ}
    (h : Escape F B t d a k) {v : H → ℝ} (hv : Covered F t a v)
    {s : ℝ} (hs : 0 ≤ s) (hop : opLE B s) :
    Aim.level B v ≤ max ((t^d:ℕ):ℝ)⁻¹ (s / gain k) :=
  (h v hv).level_le hs hop

end LogRank.GlideAim
