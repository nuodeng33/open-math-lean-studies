module

public import ARealIndexLocal.PlanarPotential

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open Set Filter Topology
noncomputable section

def planeField (F : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ F p (1,0), fderiv ℝ F p (0,1))

def rotatePair (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ*v.1-Real.sin θ*v.2,Real.sin θ*v.1+Real.cos θ*v.2)

theorem polar_r_deriv (r θ : ℝ) :
    HasDerivAt (fun s => polar s θ) (Real.cos θ,Real.sin θ) r := by
  have h := hasDerivAt_id' r
  simpa only [one_mul,polar] using (h.mul_const (Real.cos θ)).prodMk (h.mul_const (Real.sin θ))

theorem polar_θ_deriv (r θ : ℝ) :
    HasDerivAt (polar r) (-r*Real.sin θ,r*Real.cos θ) θ := by
  convert ((Real.hasDerivAt_cos θ).const_mul r).prodMk ((Real.hasDerivAt_sin θ).const_mul r) using 1
  · rfl
  · simp only [neg_mul,mul_neg]

theorem linear_pairing (L : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) :
    L v=v.1*L (1,0)+v.2*L (0,1) := by
  have he : v=v.1 • ((1,0) : ℝ × ℝ)+v.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
  calc
    L v = L (v.1 • ((1,0):ℝ × ℝ)+v.2 • ((0,1):ℝ × ℝ)) := congrArg L he
    _ = _ := by rw [map_add,map_smul,map_smul]; rfl

theorem polar_derivatives (F : (ℝ × ℝ) → ℝ) (r θ : ℝ)
    (h : DifferentiableAt ℝ F (polar r θ)) :
    deriv (fun s => F (polar s θ)) r =
      Real.cos θ*(planeField F (polar r θ)).1+Real.sin θ*(planeField F (polar r θ)).2 ∧
    deriv (fun t => F (polar r t)) θ =
      -r*Real.sin θ*(planeField F (polar r θ)).1+r*Real.cos θ*(planeField F (polar r θ)).2 := by
  have hx := (h.hasFDerivAt.comp_hasDerivAt r (polar_r_deriv r θ)).deriv
  have hy := (h.hasFDerivAt.comp_hasDerivAt θ (polar_θ_deriv r θ)).deriv
  constructor
  · change _ = Real.cos θ*(fderiv ℝ F (polar r θ) (1,0))+Real.sin θ*(fderiv ℝ F (polar r θ) (0,1))
    rw [show (fun s => F (polar s θ)) = F ∘ (fun s => polar s θ) by rfl,hx,linear_pairing]
  · change _ = -r*Real.sin θ*(fderiv ℝ F (polar r θ) (1,0))+r*Real.cos θ*(fderiv ℝ F (polar r θ) (0,1))
    rw [show (fun t => F (polar r t)) = F ∘ (polar r) by rfl,hy,linear_pairing]

theorem polar_gradient (F : (ℝ × ℝ) → ℝ) (r θ : ℝ) (hr : 0<r)
    (h : DifferentiableAt ℝ F (polar r θ)) :
    planeField F (polar r θ)=rotatePair θ
      (deriv (fun s => F (polar s θ)) r,deriv (fun t => F (polar r t)) θ/r) := by
  obtain ⟨h1,h2⟩ := polar_derivatives F r θ h
  unfold rotatePair
  rw [h1,h2]
  have hh := Real.sin_sq_add_cos_sq θ
  apply Prod.ext <;> dsimp only
  · field_simp
    linear_combination -((planeField F (polar r θ)).1)*hh
  · field_simp
    linear_combination -((planeField F (polar r θ)).2)*hh

end
end MultiplicationBudget.ARealIndexLocal
