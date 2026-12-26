import SixFreeProbability
import SixMissReduction
open Set MeasureTheory Polynomial MultiplicationBudget
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section

/-- The exact numerical comparison used to enlarge the original miss
condition into the integrated exceptional region. -/
theorem sixD_dominates_fifty :
    (50:ℝ)^(2/3:ℝ)≤68/5:=by
  let a:ℝ:=(50:ℝ)^(2/3:ℝ)
  have ha:0≤a:=by dsimp [a];positivity
  have ha3:a^3=(50:ℝ)^2:=by
    dsimp [a]
    rw [←Real.rpow_natCast ((50:ℝ)^(2/3:ℝ)) 3,
      ←Real.rpow_mul (by norm_num:(0:ℝ)≤50)]
    rw [show (2/3:ℝ)*((3:ℕ):ℝ)=2 by norm_num]
    change (50:ℝ)^((2:ℕ):ℝ)=(50:ℝ)^(2:ℕ)
    rw [Real.rpow_natCast]
  apply (pow_le_pow_iff_left₀ ha (by norm_num:(0:ℝ)≤68/5) (by decide:(3:ℕ)≠0)).mp
  rw [ha3]
  norm_num

/-- The original good region forces at least one of the actual three
maximizing chart branches (central, Omega cone, q outer). This is the
mathematical bridge from the original probability integral, not an
assumed graph-certificate or coverage hypothesis. -/
theorem sixGood_choice (p:SixFullData) (hp:p∈sixGood)
    (hc:(∀ i,|p.1.2.1 i|≤1) ∧ (∀ i,|p.1.2.2 i|≤1)):
    let γ:=p.1.1
    let Z:=sixRadius (50 * |γ|) p.1.2
    let Δ:=actualDelta γ (p.1.2.1 0) p.2.1
    let Λ:=actualLambda γ (p.1.2.1 0) p.2.1 p.2.2
    let z:=max (max (Z/(68/5)) (|γ|^(2/3:ℝ)))
      (max (Real.sqrt |Λ/γ|/57) (|Δ/γ|/(19/3)))
    γ≠0 ∧ (z=|γ|^(2/3:ℝ) ∨ z=|Δ/γ|/(19/3) ∨ z=Real.sqrt |Λ/γ|/57):=by
  dsimp only
  let γ:=p.1.1
  let Z:=sixRadius (50 * |γ|) p.1.2
  let Δ:=actualDelta γ (p.1.2.1 0) p.2.1
  let Λ:=actualLambda γ (p.1.2.1 0) p.2.1 p.2.2
  let z:=max (max (Z/(68/5)) (|γ|^(2/3:ℝ)))
    (max (Real.sqrt |Λ/γ|/57) (|Δ/γ|/(19/3)))
  change p∉sixBadRegion∪sixGammaZero at hp
  have hg:γ≠0:=by
    intro h
    apply hp
    exact Or.inr (show p∈sixGammaZero from h)
  refine ⟨hg,?_⟩
  change z=|γ|^(2/3:ℝ) ∨ z=|Δ/γ|/(19/3) ∨ z=Real.sqrt |Λ/γ|/57
  by_contra h
  have hc0:z≠|γ|^(2/3:ℝ):=fun he=>h (Or.inl he)
  have hd:z≠|Δ/γ|/(19/3):=fun he=>h (Or.inr (Or.inl he))
  have hl:z≠Real.sqrt |Λ/γ|/57:=fun he=>h (Or.inr (Or.inr he))
  have hm:=six_miss_reduction Z γ Δ Λ hg hd hl hc0
  have ht:=six_miss_t_small γ p.1.2 hc hg hm.1
  have hD:(50 * |γ|)^(2/3:ℝ)≤(68/5:ℝ) * |γ|^(2/3:ℝ):=by
    rw [Real.mul_rpow (by norm_num:(0:ℝ)≤50) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right sixD_dominates_fifty (Real.rpow_nonneg (abs_nonneg _) _)
  apply hp
  apply Or.inl
  change 0< |γ| ∧ 50 * |γ|<1 ∧ (50 * |γ|)^(2/3:ℝ)<Z ∧
    |Δ|≤(19/3) * |γ| * Z/(68/5) ∧ |Λ|≤57^2 * |γ| * (Z/(68/5))^2
  refine ⟨abs_pos.mpr hg,ht.2,hD.trans_lt hm.1,?_,hm.2.2.le⟩
  calc
    _≤(19/3) * |γ| * (Z/(68/5)):=hm.2.1.le
    _=_:=by ring

/-- No permutation of the original raw coordinates is left implicit. -/
theorem sixOriginalGood_choice (x:Fin 31→ℝ) (hx:x∈sixOriginalCube)
    (hg:x∈sixOriginalGood):
    let p:SixFullData:=(sixOriginalReorder x).1
    let γ:=p.1.1
    let Z:=sixRadius (50 * |γ|) p.1.2
    let Δ:=actualDelta γ (p.1.2.1 0) p.2.1
    let Λ:=actualLambda γ (p.1.2.1 0) p.2.1 p.2.2
    let z:=max (max (Z/(68/5)) (|γ|^(2/3:ℝ)))
      (max (Real.sqrt |Λ/γ|/57) (|Δ/γ|/(19/3)))
    γ≠0 ∧ (z=|γ|^(2/3:ℝ) ∨ z=|Δ/γ|/(19/3) ∨ z=Real.sqrt |Λ/γ|/57):=by
  have hunit (i:Fin 31):|x i|≤1:=abs_le.mpr ((Set.mem_univ_pi.mp hx) i)
  have hp:((sixOriginalReorder x).1)∈sixGood:=hg.1
  obtain ⟨_,he,ho,_,_,_⟩:=sixOriginalReorder_values x
  apply sixGood_choice _ hp
  exact ⟨fun i=>by rw [he i];exact hunit _,fun i=>by rw [ho i];exact hunit _⟩

#print axioms sixGood_choice
#print axioms sixOriginalGood_choice
end
end ChapterSixVolume
