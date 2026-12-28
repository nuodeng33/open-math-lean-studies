module
public import Ch6Upper.Plane56HeadRows
public import Ch6Upper.Plane56Analytic

@[expose] public section

/-! A right section of the scaled program gives a surjective differential
    in all 55 centered coordinates. -/
namespace Ch6Upper.Plane56
open Filter Topology Polynomial Ch6Upper.BoxInverse Ch6Upper.Eight55
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

theorem finalImage_diff (p : ProgramParams) :
    DifferentiableAt ℝ finalImage p := by
  have h : DifferentiableAt ℝ (fun q : ProgramParams => q) p := differentiableAt_id
  have z (i : Fin 55) : DifferentiableAt ℝ (fun q : ProgramParams => q.1 i) p :=
    differentiableAt_pi.mp h.fst i
  have ch : DifferentiableAt ℝ (fun q : ProgramParams => chart q.1) p :=
    (chart_analytic p.1).differentiableAt.comp p h.fst
  have c (i : Fin 55) : DifferentiableAt ℝ (fun q : ProgramParams => chart q.1 i) p :=
    differentiableAt_pi.mp ch i
  have base (n : ℕ) (i : Fin 55) (k : Fin 55) :
      DifferentiableAt ℝ (fun q : ProgramParams =>
        ((X:ℝ[X])^n+C (q.1 k)*X^3).coeff i.val) p := by
    simp only [coeff_add,coeff_C_mul]
    exact (differentiableAt_const _).add ((z k).mul (differentiableAt_const _))
  refine differentiableAt_pi.mpr fun i => ?_
  have e : (fun q : ProgramParams => finalImage q i) =
      (fun q : ProgramParams => q.2.2.2^(56-i.val) *
        (chart q.1 i + q.2.1 * (L q.1).coeff i.val + q.2.2.1 * (Q q.1).coeff i.val)) := by
    funext q
    simp only [finalImage,adjusted,chart,coeff_add,coeff_C_mul]
  rw [e]
  exact (h.snd.snd.snd.pow _).mul (((c i).add
    (h.snd.fst.mul (base 5 i 1))).add (h.snd.snd.fst.mul (base 4 i 0)))

theorem onto_of_section {x : VecN 55} {f : VecN 55 → ProgramParams}
    (hd : DifferentiableAt ℝ f x) (hx : ∀ᶠ y in 𝓝 x, finalImage (f y) = y) :
    Function.Surjective (fderiv ℝ finalImage (f x)) := by
  have eq : id =ᶠ[𝓝 x] finalImage ∘ f := hx.mono (fun _ e => e.symm)
  have hf := (finalImage_diff (f x)).hasFDerivAt.comp x hd.hasFDerivAt
  have h := (hf.congr_of_eventuallyEq eq).unique (hasFDerivAt_id x)
  intro y
  exact ⟨fderiv ℝ f x y,DFunLike.congr_fun h y⟩

#print axioms finalImage_diff
#print axioms onto_of_section
end
end Ch6Upper.Plane56
