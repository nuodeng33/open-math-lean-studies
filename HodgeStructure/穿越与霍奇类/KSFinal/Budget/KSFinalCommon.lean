import KSFinalExactBudget

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}


open KSFinal.Forms KSClifford KSClifford.System
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)
variable {I : Type} {K : I → IntermediateField ℚ ℝ}

namespace FamilyData
variable (F : FamilyData K d)

/-- Multipliers must be Hodge at every test, but need not commute with all
    real periods. -/
def letters : Set O := {A | A=(Forms.adjoint Actual.χ Actual.skew).ρ ∨
    A=(Forms.tr ℚ KSFull.C).smulRight 1 ∨
    ∃ z, (∀ i, intertwines ℝ d (F.x i) (F.y i) z.transpose) ∧
      (A = LinearMap.mulLeft ℚ z ∨ A = LinearMap.mulRight ℚ z)}

def maps := Algebra.adjoin ℚ F.letters

def products := Submodule.span ℚ {ω : Packet | ∃ A B : QMat,
    (∀ i, typeTwo d (F.x i) (F.y i) A) ∧
    (∀ i, typeTwo d (F.x i) (F.y i) B) ∧ ω=product A B}

theorem basic_le : background ℝ d ≤ F.maps := by
  apply Algebra.adjoin_mono
  rintro A (h|h|⟨z,hz,h⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr ⟨z,fun i => hz _ _ (F.norm_left i) (F.norm_right i)
    (F.orthogonal i),h⟩)

theorem common_eq (h : F.complete) : F.maps = background ℝ d := by
  unfold maps background
  congr 1
  ext A
  simp only [letters,allLetters,Set.mem_ofPred_eq,h _]

theorem each_le (i : I) : F.maps ≤ periodMaps d (F.x i) (F.y i) := by
  apply Algebra.adjoin_mono
  rintro A (h|h|⟨z,hz,h⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr ⟨z,hz i,h⟩)

theorem products_le (i : I) : F.products ≤ generatedByTwo d (F.x i) (F.y i) := by
  apply Submodule.span_mono
  rintro ω ⟨A,B,hA,hB,h⟩
  exact ⟨A,B,hA i,hB i,h⟩

theorem independent_types (hd : 0<d) (h : F.all) (B : QMat) :
    (∀ i, typeTwo d (F.x i) (F.y i) B) ↔
    typeTwo d (X (canonical hd)) (Y (canonical hd)) B := by
  have ha := F.needed hd.ne' (F.all_complete h)
  have hi : Nonempty I := by
    by_contra! hn
    have k := ha inferInstance
    rw [Module.finrank_zero_of_subsingleton] at k
    omega
  obtain ⟨i₀⟩ := hi
  have hn := frame_norm (canonical hd)
  constructor
  · intro ht
    refine ⟨(ht i₀).1,(tensor_two_iff _ _).mp ?_⟩
    exact (h 2 (asArray B)).mp (fun i => (tensor_two_iff _ _).mpr (ht i).2)
      _ _ hn.1 hn.2.1 hn.2.2
  · intro ht i
    refine ⟨ht.1,(tensor_two_iff _ _).mp ?_⟩
    exact (universal_tensor hd (canonical hd) (asArray B)).mp
      ((tensor_two_iff _ _).mpr ht.2) _ _ (F.norm_left i) (F.norm_right i) (F.orthogonal i)

theorem products_eq (hd : 0<d) (h : F.all) :
    F.products = generatedByTwo d (X (canonical hd)) (Y (canonical hd)) := by
  unfold products generatedByTwo
  simp only [F.independent_types hd h]

theorem polarized (hd : 0 < d) (i : I) :
    let J := periodV ℝ d (F.x i) (F.y i)
    (J*J = -1 ∧ ∃ P : QMat, KSEnergy.Polar J (base ℝ P)) ∧
    Pure₄ (complexMat J) (fun a b c e => (observedQ a b c e : ℂ)) ∧
    Pure₄ (complexMat J) (fun a b c e => (zL ℚ a b c e : ℂ)) := by
  have h := F.orthogonal i
  obtain ⟨_,hx,hy⟩ := complex_weights (F.norm_left i) (F.norm_right i) h
  dsimp only
  rw [cx_period]
  refine ⟨allPolar hd _ _ (F.norm_left i) (F.norm_right i) h,?_,?_⟩
  · simpa only [cx_observation] using hx
  · simpa only [cx_raw] using hy

theorem all_tests (hd : 0<d) (h : F.all) :
    (∀ B : QMat, (∀ i, typeTwo d (F.x i) (F.y i) B) ↔
      ∃ a b : ℚ, B=a • actual.χ+b • (pos d*actual.χ)) ∧
    (∀ ω ∈ F.products, certificate ω=0) ∧
    (∀ e : ℚ, 0≤e → ((∃ A ∈ F.maps, euclidean.within A (wanted d) e) ↔
      (2:ℚ)⁻¹ ≤ e)) ∧
    (∃ U ∈ F.maps, ∃ V ∈ F.maps,
      wanted d = U * (measure Actual.χ Actual.skew observedQ + V)) := by
  rw [F.common_eq (F.all_complete h),F.products_eq hd h]
  have he := (frame_norm (canonical hd)).2.2
  have hc := one_period (canonical hd) hd
  exact ⟨fun B => (F.independent_types hd h B).trans (type_iff hd.ne' he hc B),
    fun _ hv => certificate_zero hd.ne' he hc hv,
    ordinary_threshold ℝ hd.ne', (exact_original ℝ hd.ne').2⟩

end FamilyData

end Budget
end
end KSFinal
