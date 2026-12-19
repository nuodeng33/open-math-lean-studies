module

public import RankRecovery

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Rank
variable {U V : Dict (Ambient n) m} {x y z : Code m} {C : Fin m → Code m}
  {s h e a B γ : ℝ}

open Sparse
open scoped Sparse
variable {π : Measure (Finset (Fin m))} {ν : Measure ℝ}
  [IsProbabilityMeasure π] [IsProbabilityMeasure ν]

theorem coherence (hr : RankAt V s) (hs : 0 < s) (i j : Fin m) (h : i ≠ j) :
    |⟪(V i:Ambient n),(V j:Ambient n)⟫| ≤ 1-s^2/2 := by
  have hh (t : ℝ) : s ≤ ‖(V i:Ambient n)+t • (V j:Ambient n)‖ := by
    let z : Code m := Pi.single i 1 + Pi.single j t
    have hb := cs (EuclideanSpace.single i (1:ℝ)) (WithLp.toLp 2 z : Ambient m)
    have hm : 1 ≤ ‖(WithLp.toLp 2 z : Ambient m)‖ := by
      rw [EuclideanSpace.inner_single_left] at hb
      have hi : (WithLp.toLp 2 z : Ambient m) i = 1 := by
        change z i = 1
        simp [z,h]
      change z i = 1 at hi
      simpa [hi] using hb
    have he := (mul_le_mul_of_nonneg_left hm hs.le).trans (hr z)
    simpa [z] using he
  have ha := pow_le_pow_left₀ hs.le (hh 1) 2
  have hb := pow_le_pow_left₀ hs.le (hh (-1)) 2
  rw [one_smul,norm_add_sq_real,unit_norm,unit_norm] at ha
  rw [neg_one_smul,← sub_eq_add_neg,norm_sub_sq_real,unit_norm,unit_norm] at hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem mean_floor (ha : 0 < a) (_hγ : 0 < γ)
    (hν : Integrable (fun x => x^2) ν) (hpos : ∀ᵐ x ∂ν, 0 ≤ x)
    (hsolo : ∀ i : Fin m, γ ≤ π.real {{i}} * ν.real (Ici a)) (i : Fin m) :
    γ*a ≤ mean π ν i := by
  let A := select {i} (Ici a)
  have hm : MeasurableSet A := select_meas _ measurableSet_Ici
  have hb : γ ≤ (joint π ν).real A := by simpa [A,select_mass] using hsolo i
  have hh : (∫ ω, A.indicator (fun _ => a) ω ∂joint π ν) ≤
      ∫ ω, active ω i ∂joint π ν := by
    refine integral_mono_ae ((integrable_const _).indicator hm) (active_int π hν i) ?_
    filter_upwards [active_pos π hpos] with ω hω
    by_cases hw : ω ∈ A
    · rw [indicator_of_mem hw]
      have ht : a ≤ ω.2 i := selected hw i (Finset.mem_singleton_self _)
      have hs : ω.1 = {i} := hw.1
      simpa [active,hs] using ht
    rw [indicator_of_notMem hw]
    exact hω i
  rw [integral_indicator_const _ hm,smul_eq_mul,active_mean] at hh
  exact (mul_le_mul_of_nonneg_right hb ha.le).trans hh

theorem pos_budget [NeZero m] (ha : 0 < a) (hγ : 0 < γ)
    (hν : Integrable (fun x => x^2) ν) (hpos : ∀ᵐ x ∂ν, 0 ≤ x)
    (hsolo : ∀ i : Fin m, γ ≤ π.real {{i}} * ν.real (Ici a)) : 0 < budget π ν :=
  Finset.sum_pos (fun i _ => (mul_pos hγ ha).trans_le (mean_floor ha hγ hν hpos hsolo i))
    Finset.univ_nonempty

end Rank
end Dictionary
