module

public import MAISO2Batch

@[expose] public section

/-! Two ordinary real MVTs put the first and second Bernstein
differences inside the generic empirical stencils. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}


variable {f : ℝ → ℝ}

def samples (v : Batch) (f : ℝ → ℝ) (j : ℕ) := f (v.loc j)

def slopes (v : Batch) (f : ℝ → ℝ) (j : ℕ) := fd (samples v f) j/v.step

def curv (v : Batch) (f : ℝ → ℝ) (j : ℕ) := fd (slopes v f) j/v.step

theorem diff_hit (hf : Differentiable ℝ f) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ y ∈ Ioo x (x+t), (f (x+t) - f x)/t = deriv f y := by
  obtain ⟨y,hy,hd⟩ := exists_deriv_eq_slope f (show x < x+t by linarith)
    hf.continuous.continuousOn hf.differentiableOn
  exact ⟨y,hy,by simpa using hd.symm⟩

theorem second_hit (hf : Differentiable ℝ f) (hd : Differentiable ℝ (deriv f))
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ y ∈ Ioo x (x+2*t), ((f (x+t+t)-f (x+t))/t-(f (x+t)-f x)/t)/t = deriv (deriv f) y := by
  let g := fun x => (f (x+t)-f x)/t
  have hg (x : ℝ) : HasDerivAt g ((deriv f (x+t)-deriv f x)/t) x := by
    simpa [g] using ((((hf (x+t)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const t)).sub
      (hf x).hasDerivAt).div_const t)
  obtain ⟨u,hu,he⟩ := diff_hit (show Differentiable ℝ g from fun u => (hg u).differentiableAt) x ht
  obtain ⟨w,hw,he'⟩ := diff_hit hd u ht
  exact ⟨w,⟨by linarith [hu.1,hw.1],by linarith [hu.2,hw.2]⟩,he.trans ((hg u).deriv.trans he')⟩

theorem samples_stencil (v : Batch) (f : ℝ → ℝ) :
    stencil v f v.size (samples v f) :=
  ⟨le_rfl,Nat.le_add_right _ _,fun k => ⟨v.loc k,by rw [sub_self,abs_zero]; linarith [v.stride],rfl⟩⟩

theorem slopes_stencil (v : Batch) (hf : Differentiable ℝ f) :
    stencil v (deriv f) (v.n+1) (slopes v f) := by
  refine ⟨by unfold Batch.size; omega,by unfold Batch.size; omega,?_⟩
  intro k
  obtain ⟨u,hu,he⟩ := diff_hit hf (v.loc k) v.stride
  refine ⟨u,?_,?_⟩
  · rw [abs_of_pos (sub_pos.mpr hu.1)]
    linarith [hu.2,v.stride]
  · simpa only [slopes,fd,samples,v.next] using he

theorem curv_stencil (v : Batch) (hf : Differentiable ℝ f) (hd : Differentiable ℝ (deriv f)) :
    stencil v (deriv (deriv f)) v.n (curv v f) := by
  refine ⟨by unfold Batch.size;omega,le_rfl,?_⟩
  intro k
  obtain ⟨u,hu,he⟩ := second_hit hf hd (v.loc k) v.stride
  refine ⟨u,?_,?_⟩
  · rw [abs_of_pos (sub_pos.mpr hu.1)]
    linarith [hu.2]
  · simpa only [curv,slopes,fd,samples,v.next] using he

def runMean (v : Batch) (f : ℝ → ℝ) (z : ℝ) :=
  avgCount (coinAt v.b z) v.size (samples v f)

def runSlope (v : Batch) (f : ℝ → ℝ) (z : ℝ) :=
  avgCount (coinAt v.b z) (v.n+1) (slopes v f)

def runCurv (v : Batch) (f : ℝ → ℝ) (z : ℝ) :=
  (1-1/(v.size:ℝ))*avgCount (coinAt v.b z) v.n (curv v f)

theorem run_deriv (v : Batch) (f : ℝ → ℝ) (z : ℝ) :
    HasDerivAt (runMean v f) (runSlope v f z) z := by
  convert read_deriv v.b z (v.n+1) (samples v f) using 1
  · rfl
  · unfold runSlope
    rw [show slopes v f = fun i => v.step⁻¹ * fd (samples v f) i by
      funext i;rw [slopes,div_eq_inv_mul],avg_mul]
    simp only [Batch.step,Batch.size,inv_div,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring

theorem slope_deriv (v : Batch) (f : ℝ → ℝ) (z : ℝ) :
    HasDerivAt (runSlope v f) (runCurv v f z) z := by
  convert read_deriv v.b z v.n (slopes v f) using 1
  · rfl
  · unfold runCurv
    rw [show curv v f = fun i => v.step⁻¹ * fd (slopes v f) i by
      funext i;rw [curv,div_eq_inv_mul],avg_mul]
    simp only [Batch.step,Batch.size,inv_div,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    field_simp;ring

#print axioms run_deriv
#print axioms slope_deriv
#print axioms curv_stencil

end
end MAIS.O2.Scalar
