module

public import RankSolo
public import RankInverse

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

def D0 (m : ℕ) (h s e A lam B : ℝ) :=
  coeff m h s * (e * A + Real.sqrt (((2 : ℕ) : ℝ)*lam*B))
def delta (m : ℕ) (h s e A lam B α : ℝ) :=
  (B-A+D0 m h s e A lam B+A*e)/α
def errCap (m : ℕ) (h s e A lam B α : ℝ) :=
  1-(1-e)/(1+delta m h s e A lam B α)

/-- Integrated mass budget for approximate solo columns. -/
theorem mass_budget (H : Columns V U C e h) (Hrank : RankAt V s)
    (hs : 0 < s) (he : 0 ≤ e) (hh : 0 ≤ h) (hsmall : Real.sqrt m * e ≤ s/2)
    (hl : 0 < lam) (hB : 0 < B) (hν : Integrable (fun x => x^2) ν)
    (hpos : ∀ᵐ x ∂ν, 0 ≤ x)
    (hu : objective lam (law V π ν) U ≤ lam * B) :
    ∑ i, mean π ν i * mass (C i) ≤ B + D0 m h s e (budget π ν) lam B := by
  let t := Real.sqrt (2*lam*B)
  have ht : 0 < t := by unfold t; positivity
  have hc : 0 ≤ coeff m h s := by unfold coeff; positivity
  obtain ⟨hi,hi'⟩ := risk hl hν U V π
  obtain ⟨hm,hm'⟩ := mass_int π hν
  obtain ⟨hw,hw'⟩ := column_int π hν C
  let f := fun ω => loss lam (signal V ω) U
  let g := fun ω : Sample m => mass (active ω)
  have hk : Integrable (fun ω => t/2 + loss lam (signal V ω) U/t) (joint π ν) :=
    (integrable_const (t/2)).add (hi.div_const t)
  have hg : Integrable (fun ω => e * mass (active ω) +
      (t/2 + loss lam (signal V ω) U/t)) (joint π ν) := (hm.const_mul e).add hk
  have ht' : ∑ i, mean π ν i * mass (C i) ≤
      ∫ ω, f ω / lam + coeff m h s * (e * g ω + (t/2 + f ω/t)) ∂joint π ν := by
    rw [← hw']
    refine integral_mono_ae hw ((hi.div_const _).add (hg.const_mul _)) ?_
    filter_upwards [active_pos π hpos] with ω hω
    unfold f g
    rw [signal_eq]
    exact point_cost H Hrank hs he hh hsmall hl hω ht
  apply ht'.trans
  unfold f g
  rw [integral_add (hi.div_const _) (hg.const_mul _),integral_div,integral_const_mul,
    integral_add (hm.const_mul _) hk,
    integral_add (integrable_const _) (hi.div_const _),integral_const_mul,integral_const,
    integral_div,hi',hm',show (joint π ν).real univ = 1 by simp,one_smul]
  apply add_le_add
  · rw [div_le_iff₀ hl,mul_comm]
    exact hu
  unfold D0
  apply mul_le_mul_of_nonneg_left _ hc
  apply add_le_add le_rfl
  change t/2 + _ ≤ t
  have ht₂ : t^2 = 2*lam*B := Real.sq_sqrt (by positivity)
  rw [← le_sub_iff_add_le',div_le_iff₀ ht]
  nlinarith

theorem mass_low (H : Columns V U C e h) (i : Fin m) :
    1-e ≤ mass (C i) := by
  have ht := norm_fit U (C i)
  rw [lmass (H.pos i)] at ht
  have h₁ := norm_add_le ((V i:Ambient n) - fit U (C i)) (fit U (C i))
  rw [sub_add_cancel,unit_norm] at h₁
  linarith [H.approx i]

omit [IsProbabilityMeasure π] [IsProbabilityMeasure ν] in
theorem mass_cap (H : Columns V U C e h) {α : ℝ} (ha : 0 < α)
    (hα : ∀ i, α ≤ mean π ν i)
    (hb : ∑ i, mean π ν i * mass (C i) ≤ B + D0 m h s e (budget π ν) lam B)
    (i : Fin m) :
    mass (C i) ≤ 1+delta m h s e (budget π ν) lam B α := by
  have hn (j : Fin m) : 0 ≤ mass (C j) - (1-e) := sub_nonneg.mpr (mass_low H j)
  have ht := Finset.single_le_sum (f:=fun j => mean π ν j * (mass (C j)-(1-e)))
    (fun j _ => mul_nonneg (ha.le.trans (hα j)) (hn j)) (Finset.mem_univ i)
  simp_rw [mul_sub _ _ (1-e)] at ht
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at ht
  rw [delta,← sub_le_iff_le_add',le_div_iff₀ ha]
  unfold budget at hb ⊢
  nlinarith [mul_le_mul_of_nonneg_right (hα i) (hn i), mul_nonneg ha.le
    (show 0 ≤ e from (norm_nonneg _).trans (H.approx i))]

end Rank
end Dictionary
