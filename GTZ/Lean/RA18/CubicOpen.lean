module

public import Mathlib.Analysis.Matrix.PosDef

public import RA18.CubicSign
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fin.VecNotation

/-! One perturbation makes all twenty principal tests strictly negative. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Cubic
open Matrix Finset Saturated

open Filter Topology
variable {A : Frame 6 3} {w : Fin 6 → ℝ} {I : Finset (Fin 6)}

theorem slack_symm (A : Frame 6 3) (w : Fin 6 → ℝ) (I : Finset (Fin 6)) :
    (slack A w I)ᵀ = slack A w I := by
  simp only [slack,transpose_mul,diagonal_transpose,transpose_transpose,Matrix.mul_assoc]

def raise (w : Fin 6 → ℝ) (s : ℝ) (i : Fin 6) := (1+s)*w i

theorem neg_at (hm : Minimum A w) (ht : ∑ i, w i < 1) (hc : I.card = 3) :
    ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), (slack A (raise w s) I).det < 0 := by
  have hp : Index.Two (fun u => u ⬝ᵥ (slack A w I *ᵥ u)) := by
    simp only [slack_eval]
    exact hm.balanced_two ht (by decide) hc
  obtain ⟨x,y,hx,hy⟩ := plane (slack_symm A w I) hp
  obtain ⟨z,hz,hg⟩ := hm.lost I hc
  let f (a b : Fin 3 → ℝ) (s : ℝ) := a ⬝ᵥ (slack A (raise w s) I *ᵥ b)
  have hf (a b : Fin 3 → ℝ) : Continuous (f a b) := by
    have hd : Continuous (fun s => slack A (raise w s) I) := by
      have hv : Continuous (fun (s : ℝ) i => (if i ∈ I then (1:ℝ) else 0)-raise w s i) := by
        unfold raise
        fun_prop
      exact (continuous_const.matrix_mul hv.matrix_diagonal).matrix_mul continuous_const
    exact continuous_const.dotProduct (hd.matrix_mulVec continuous_const)
  have h₀ : raise w 0 = w := by ext i; simp [raise]
  have ha : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < f x x s :=
    (hf x x).continuousAt.continuousWithinAt.eventually
      (lt_mem_nhds (show 0 < f x x 0 by simpa only [f,h₀] using hx))
  have hb : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < leading (slack A (raise w s) I) x y :=
    (((hf x x).mul (hf y y)).sub ((hf x y).pow 2)).continuousAt.continuousWithinAt.eventually
      (lt_mem_nhds (show 0 < leading (slack A (raise w 0) I) x y by rwa [h₀]))
  filter_upwards [ha,hb,small_positive] with s h₁ h₂ hs
  apply negative (slack_symm A (raise w s) I) h₁ h₂ (z := z)
  have hq : cost A (raise w s) z = (1+s) * cost A w z := by
    simp only [cost,raise,mul_sum,mul_assoc]
  rw [slack_eval,gap,hq]
  rw [gap] at hg
  linarith only [hg,mul_pos hs (cost_pos hm.full hm.pos hz)]


def witness (A : Frame 6 3) (w : Fin 6 → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ (∑ i, w i) < 1 ∧
    ∀ I : Finset (Fin 6), I.card = 3 → (slack A w I).det < 0

theorem strictly_negative (hm : Minimum A w) (ht : ∑ i, w i < 1) :
    ∃ v : Fin 6 → ℝ, witness A v := by
  have ha : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), ∀ I : Finset (Fin 6),
      I.card = 3 → (slack A (raise w s) I).det < 0 := by
    rw [Filter.eventually_all]
    intro I
    by_cases hc : I.card = 3
    · exact (neg_at hm ht hc).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hc h).elim
  have hb : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), (1+s) * ∑ i, w i < 1 :=
    (((continuous_const.add continuous_id).mul continuous_const :
      Continuous (fun s : ℝ => (1+s) * ∑ i, w i)).continuousAt.continuousWithinAt.eventually
      (gt_mem_nhds (show (1+(0:ℝ)) * ∑ i, w i < 1 by simpa using ht)))
  obtain ⟨s,hs,hb',ha'⟩ := (small_positive.and (hb.and ha)).exists
  refine ⟨raise w s,fun i => mul_pos (by positivity) (hm.pos i),?_,ha'⟩
  simpa only [raise,← mul_sum] using hb'

theorem full (hw : witness A w) : Function.Injective A.mulVec := by
  have hd := hw.2.2 {0,1,2} (by decide)
  intro u v he
  apply Matrix.mulVec_injective_of_det_ne_zero hd.ne
  simp only [slack,← mulVec_mulVec,he]

theorem no_selection (hw : witness A w) : ¬ Selects A w := by
  rintro ⟨I,hc,hi⟩
  have he : (slack A w I).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
    · rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial,slack_symm]
    intro y
    rw [star_trivial,slack_eval]
    exact sub_nonneg.mpr (hi y)
  exact (hw.2.2 I hc).not_ge he.det_nonneg

theorem failure :
    ¬ Weighted 3 ↔ ∃ (A : Frame 6 3) (w : Fin 6 → ℝ), witness A w := by
  constructor
  · intro h
    obtain ⟨r,n,C,v,he⟩ := minimum_exists (fun h' =>
      h (weighted_of_original h' (by decide : 1 ≤ 3)))
    have hu : r = 3 := by
      have hr := he.rank
      by_contra hn
      exact h (he.smaller 3 (by decide) (by omega))
    subst r
    have hn := he.six
    subst n
    exact ⟨C,strictly_negative he.minimum he.budget⟩
  rintro ⟨A,w,hw⟩ hh
  exact no_selection hw (hh A w (full hw) hw.1 hw.2.1.le)

end RA18.Weight.Cubic
