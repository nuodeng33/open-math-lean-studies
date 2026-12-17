module

public import MAISO2Tight

@[expose] public section

/-! Completion after localization. A tight patch calls one of two
reflected shoulder plans, and every loose patch uses a point mass.
All can spend the same budget, using the early-stop constructor. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}


variable {r η ζ : ℝ}

theorem patch_plan (hu : B < 1) (hd : 0 < δ) (hr : 0 < r) (ha : 0 < a)
    (hB : B = a+r*(1+δ)) (hD : 2*δ*(1+a) = r*(1-δ^2))
    {v : Batch} {F : ℝ → ℝ}
    (he : middle_output δ v F) (hv : v.b = 1-2*ζ) (hz : ζ ∈ Ico (0:ℝ) (1/2))
    (hη : 0 < η) (j : Patch) :
    guarantees (fun π i y => (π,y) ∈ experiment (interval B) guess δ i ∧
      π ∈ chamber B δ a r j) ζ v.size ((r+η)/2) := by
  cases j with
  | inl b =>
    let t := if b then a else -a
    have ht : |t| = a := by cases b <;> simp [t,abs_of_pos ha]
    obtain ⟨g,hg,hg'⟩ := shoulder_plan (t:=t) hu hd hr (by rwa [ht]) (by rwa [ht])
      he hv hz hη
    refine ⟨g,hg,?_⟩
    rintro π ⟨⟩ y ⟨hy,hπ⟩
    refine hg' π () y ⟨hy,abs_le.mpr ?_⟩
    have h : coord y ∈ Icc (-B) B := hy.1
    have h1 := hπ y hy
    cases b
    · change coord y < -a+r*(1+δ) at h1
      change -_ ≤ coord y - -a ∧ coord y - -a ≤ _
      constructor <;>linarith [h.1]
    · change a-r*(1+δ) < coord y at h1
      change -_ ≤ coord y - a ∧ coord y - a ≤ _
      constructor <;>linarith [h.2]
  | inr z =>
    let μ : Randomized ScalarRows :=
      ⟨Measure.dirac (((),fun _ => θ z.val z.property) : Report ScalarRows),inferInstance⟩
    refine ⟨_,Plan.stop v.size μ,?_⟩
    rintro π ⟨⟩ y ⟨hy,hπ⟩
    have h : coord y ∈ Ioo (z.val-r) (z.val+r) := hπ y hy
    simp only [E,μ,integral_dirac,cost,if_true,dist_coord,coord_θ]
    exact div_le_div_of_nonneg_right (abs_le.mpr
      ⟨by linarith [h.1],by linarith [h.2]⟩) (by norm_num)

#print axioms patch_plan

end
end MAIS.O2.Scalar
