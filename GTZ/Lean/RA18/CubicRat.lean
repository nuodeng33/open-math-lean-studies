module

public import RA18.CubicOpen
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fin.VecNotation

/-! Strict feasibility over the reals is equivalent to feasibility over the rationals. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Cubic
open Matrix Finset Saturated

open Filter Topology
abbrev RatFrame := Matrix (Fin 6) (Fin 3) ℚ
abbrev RealData := Frame 6 3 × (Fin 6 → ℝ)
abbrev RatData := RatFrame × (Fin 6 → ℚ)

def good := {d : RealData | witness d.1 d.2}

theorem isOpen_good : IsOpen good := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨A,w⟩ ⟨hw,ht,hg⟩
  have hv (i : Fin 6) : Continuous (fun d : RealData => d.2 i) :=
    (continuous_apply i).comp continuous_snd
  have h₀ : ∀ᶠ d : RealData in 𝓝 (A,w), ∀ i, 0 < d.2 i := by
    rw [Filter.eventually_all]
    exact fun i => (hv i).continuousAt.eventually (lt_mem_nhds (hw i))
  have h₁ : ∀ᶠ d : RealData in 𝓝 (A,w), ∑ i, d.2 i < 1 :=
    (continuous_finsetSum univ (fun i _ => hv i)).continuousAt.eventually (gt_mem_nhds ht)
  have h₂ : ∀ᶠ d : RealData in 𝓝 (A,w), ∀ I : Finset (Fin 6), I.card = 3 →
      (slack d.1 d.2 I).det < 0 := by
    rw [Filter.eventually_all]
    intro I
    by_cases hc : I.card = 3
    · have hv' : Continuous (fun (d : RealData) i => (if i ∈ I then (1:ℝ) else 0)-d.2 i) :=
        continuous_pi (fun i => continuous_const.sub (hv i))
      have hh : Continuous (fun d : RealData => slack d.1 d.2 I) :=
        (continuous_fst.matrix_transpose.matrix_mul hv'.matrix_diagonal).matrix_mul continuous_fst
      have hk : ∀ᶠ d : RealData in 𝓝 (A,w), (slack d.1 d.2 I).det < 0 :=
        hh.matrix_det.continuousAt.eventually (gt_mem_nhds (hg I hc))
      exact hk.mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hc h).elim
  exact h₀.and (h₁.and h₂)

def realData (d : RatData) : RealData :=
  (d.1.map (fun x => (x:ℝ)),fun i => (d.2 i:ℝ))

theorem dense : DenseRange realData := by
  have hs (κ : Type) : DenseRange (fun z : κ → ℚ => fun i => (z i : ℝ)) :=
    DenseRange.piMap (X := fun _ : κ => ℚ) (Y := fun _ => ℝ)
      (f := fun _ u => (u : ℝ)) (fun _ => Rat.denseRange_cast)
  have hA : DenseRange (fun A : RatFrame => A.map (fun x => (x:ℝ))) := by
    exact DenseRange.piMap (X := fun _ : Fin 6 => Fin 3 → ℚ) (Y := fun _ => Fin 3 → ℝ)
      (f := fun _ z i => (z i : ℝ)) (fun _ => hs (Fin 3))
  exact hA.prodMap (hs (Fin 6))

def ratSlack (A : RatFrame) (w : Fin 6 → ℚ) (I : Finset (Fin 6)) :=
  Aᵀ * diagonal (fun i => (if i ∈ I then 1 else 0)-w i) * A

def check (A : RatFrame) (w : Fin 6 → ℚ) : Prop :=
  (∀ i, 0 < w i) ∧ (∑ i, w i) < 1 ∧
    ∀ I : Finset (Fin 6), I.card = 3 → (ratSlack A w I).det < 0

instance (A : RatFrame) (w : Fin 6 → ℚ) : Decidable (check A w) := by
  unfold check
  infer_instance

theorem check_iff (d : RatData) : check d.1 d.2 ↔ realData d ∈ good := by
  have hv (I : Finset (Fin 6)) :
      ((ratSlack d.1 d.2 I).det : ℝ) = (slack (realData d).1 (realData d).2 I).det := by
    rw [Rat.cast_det]
    congr 1
    ext i j
    simp [ratSlack,slack,Matrix.mul_apply,realData,Matrix.diagonal_apply,apply_ite (fun x : ℚ => (x:ℝ))]
  change _ ↔ witness (realData d).1 (realData d).2
  unfold check witness
  simp_rw [← hv]
  simp [realData,← Rat.cast_sum]
  intros
  norm_cast

theorem failure_iff_rat :
    ¬ Weighted 3 ↔ ∃ (A : RatFrame) (w : Fin 6 → ℚ), check A w := by
  rw [failure]
  constructor
  · rintro ⟨A,w,hw⟩
    obtain ⟨d,h⟩ := dense.exists_mem_open isOpen_good ⟨(A,w),hw⟩
    exact ⟨d.1,d.2,(check_iff d).mpr h⟩
  rintro ⟨A,w,hw⟩
  exact ⟨_,_,(check_iff (A,w)).mp hw⟩

end RA18.Weight.Cubic
