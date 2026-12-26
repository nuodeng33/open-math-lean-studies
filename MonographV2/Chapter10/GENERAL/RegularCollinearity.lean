import RankBridge
namespace MF01.General
open Set
noncomputable section
variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]

def collinearRegular (F1 F2 : P₀ × R3 → R3) : Set (P₀ × R3 × R3) :=
  {w | ∃ t : ℝ, F1 (w.1,w.2.1) = t • F2 (w.1,w.2.2) ∧
    (fderiv ℝ (fun u => F1 (w.1,u)) w.2.1).IsInvertible}

def incidence (F1 F2 : P₀ × R3 → R3) (w : ((P₀ × R3) × ℝ) × R3) : R3 :=
  F1 (w.1.1.1,w.2) - w.1.2 • F2 w.1.1

def forgetScalar (w : ((P₀ × R3) × ℝ) × R3) : P₀ × R3 × R3 :=
  (w.1.1.1,w.2,w.1.1.2)

theorem slice_fderiv {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E × G → G} {p : E} {x : G}
    (h : DifferentiableAt ℝ f (p,x)) :
    fderiv ℝ (fun z => f (p,z)) x = fderiv ℝ f (p,x) ∘L ContinuousLinearMap.inr ℝ E G := by
  have he : HasFDerivAt (fun z:G => (p,z)) (ContinuousLinearMap.inr ℝ E G) x := by
    convert (hasFDerivAt_const p x).prodMk (hasFDerivAt_id x) using 1 <;> rfl
  exact (h.hasFDerivAt.comp x he).fderiv

omit [FiniteDimensional ℝ P₀] in
theorem incidence_smooth {F1 F2 : P₀ × R3 → R3}
    (h1 : ContDiff ℝ 1 F1) (h2 : ContDiff ℝ 1 F2) :
    ContDiff ℝ 1 (incidence F1 F2) := by unfold incidence; fun_prop

/-- The rank-three stratum uses three solved coordinates at the cost of only
one additional collinearity scalar. Prior flags are retained as parameters. -/
theorem regular_collinear_cover {F1 F2 : P₀ × R3 → R3}
    (h1 : ContDiff ℝ 1 F1) (h2 : ContDiff ℝ 1 F2) :
    ∃ (g : ℕ → ((P₀ × R3) × ℝ) → P₀ × R3 × R3) (s : ℕ → Set ((P₀ × R3) × ℝ)),
      ThinCover g s (collinearRegular F1 F2) := by
  have hsm := incidence_smooth h1 h2
  obtain ⟨g,s,hg⟩ := regular_level_cover (y := (0:R3)) hsm
  have hd : Differentiable ℝ (forgetScalar : ((P₀ × R3) × ℝ) × R3 → P₀ × R3 × R3) := by
    unfold forgetScalar
    fun_prop
  have hi := thin_image hd hg
  refine ⟨_,_,hi.1, ?_⟩
  apply Subset.trans ?_ hi.2
  rintro ⟨p,u,v⟩ ⟨t,ht,hI⟩
  refine ⟨⟨⟨(p,v),t⟩,u⟩,⟨?_,?_⟩,rfl⟩
  · exact sub_eq_zero.mpr ht
  · rw [← slice_fderiv (hsm.differentiable one_ne_zero _)]
    change (fderiv ℝ (fun z => F1 (p,z)-t • F2 (p,v)) u).IsInvertible
    rw [fderiv_sub_const]
    exact hI

theorem regular_dimension (p : Type*) [NormedAddCommGroup p] [NormedSpace ℝ p]
    [FiniteDimensional ℝ p] :
    Module.finrank ℝ ((p × R3) × ℝ) + 1 < Module.finrank ℝ (p × R3 × R3) := by
  simp [Module.finrank_prod,R3]

#print axioms regular_collinear_cover
#print axioms regular_dimension
end
end MF01.General
