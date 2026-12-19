module

public import RankBudget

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

variable {α c g : ℝ}

theorem alignment (H : Columns V U C e h) (he' : e < 1) {d : ℝ}
    (i : Fin m) (hb : mass (C i) ≤ 1+d) :
    ∃ j, (1-e)/(1+d) ≤ ⟪(U j:Ambient n),(V i:Ambient n)⟫ := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun j => ⟪(U j:Ambient n),(V i:Ambient n)⟫) ⟨i,Finset.mem_univ _⟩
  have h₁ := cs ((V i:Ambient n) - fit U (C i)) (V i:Ambient n)
  rw [inner_sub_left,real_inner_self_eq_norm_sq,unit_norm] at h₁
  have h₂ : ⟪fit U (C i),(V i:Ambient n)⟫ ≤ mass (C i) * ⟪(U j:Ambient n),(V i:Ambient n)⟫ := by
    rw [fit,sum_inner,mass,Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hj k (Finset.mem_univ _)) (H.pos i k)
  have hp : 0 < mass (C i) := lt_of_lt_of_le (by linarith) (mass_low H i)
  have ht : 0 < mass (C i) * ⟪(U j:Ambient n),(V i:Ambient n)⟫ := by linarith [H.approx i]
  have hs := pos_of_mul_pos_right ht hp.le
  refine ⟨j,(div_le_iff₀ (hp.trans_le hb)).mpr ?_⟩
  linarith [mul_le_mul_of_nonneg_right hb hs.le,H.approx i]

theorem from_budget (Hrank : RankAt V s)
    (hs : 0 < s) (hl : 0 < lam) (hB : 0 < B) (ha : 0 < a)
    (hν : Integrable (fun x => x^2) ν) (hpos : ∀ᵐ x ∂ν, 0 ≤ x)
    (hγ : 0 < γ) (hsolo : ∀ i : Fin m, γ ≤ π.real {{i}} * ν.real (Ici a))
    (ha' : 0 < α) (hα : ∀ i, α ≤ mean π ν i)
    (hsmall : Real.sqrt m * err lam B γ a ≤ s/2)
    (he' : err lam B γ a < 1)
    (hc : ∀ i j, i ≠ j → |⟪(V i:Ambient n),(V j:Ambient n)⟫| ≤ c)
    (sep : errCap m (height B γ a) s (err lam B γ a) (budget π ν) lam B α < (1-c)/4)
    (hu : objective lam (law V π ν) U ≤ lam * B) :
    Recovers V U (errCap m (height B γ a) s (err lam B γ a) (budget π ν) lam B α) := by
  obtain ⟨C,H⟩ := columns hl hν ha hB hγ hu hsolo
  have ht := mass_budget H Hrank hs (by unfold err; positivity)
    (by unfold height; positivity) hsmall hl hB hν hpos hu
  apply cap_matching _ _ (cap_isolation hc sep)
  intro i
  rw [errCap,sub_sub_cancel]
  exact alignment H he' i (mass_cap H ha' hα ht i)

def inflated (n : ℕ) (A lam v g : ℝ) := A + (n*v/((2 : ℕ) : ℝ)+g)/lam
def resolution (m : ℕ) (s a γ α A lam B : ℝ) :=
  errCap m (height B γ a) s (err lam B γ a) A lam B α

/-- §4 correlated full-column-rank recovery with Gaussian variance v and
additive objective gap g. The factor 2√m h/s here improves 2m h/s. -/
theorem full_rank (Hrank : RankAt V s)
    (hs : 0 < s) (hl : 0 < lam) (ha : 0 < a)
    (hν : Integrable (fun x => x^2) ν) (hpos : ∀ᵐ x ∂ν, 0 ≤ x)
    (hγ : 0 < γ) (hsolo : ∀ i : Fin m, γ ≤ π.real {{i}} * ν.real (Ici a))
    (ha' : 0 < α) (hα : ∀ i, α ≤ mean π ν i) (hA : 0 < budget π ν)
    (hg : 0 ≤ g)
    (hc : ∀ i j, i ≠ j → |⟪(V i:Ambient n),(V j:Ambient n)⟫| ≤ c)
    (hu : objective lam (noisy (law V π ν) v) U ≤
      objective lam (noisy (law V π ν) v) V + g) :
    let A := budget π ν; let B := inflated n A lam v g
    Real.sqrt m * err lam B γ a ≤ s/2 → err lam B γ a < 1 →
      resolution m s a γ α A lam B < (1-c)/4 →
        Recovers V U (resolution m s a γ α A lam B) := by
  intro A B hsmall he' sep
  have hB : 0 < B := by
    change 0 < budget π ν + (n*(v:ℝ)/2+g)/lam
    positivity
  apply from_budget Hrank hs hl hB ha hν hpos hγ hsolo ha' hα hsmall he' hc sep
  have hm := signal_moment V π hν
  have h₁ := (comparison hm hl U v).1.trans hu
  have h₂ := (comparison hm hl V v).2
  have h₃ := risk_truth hl hν hpos V π
  unfold B inflated A
  rw [mul_add,mul_div_cancel₀ _ hl.ne']
  linarith

#print axioms full_rank
end Rank
end Dictionary
