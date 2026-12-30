import KSFullAverage

namespace KSTorus
open MeasureTheory Filter Set Finset
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ}

def direction (f : E → ℝ) (hf : ContDiff ℝ 1 f) (v : E) : C(E,ℝ) :=
  ⟨fun x => fderiv ℝ f x v,(hf.continuous_fderiv (by decide)).clm_apply continuous_const⟩

theorem zeroAverage (f : E → ℝ) (hf : ContDiff ℝ 1 f) (v : E)
    (hp : ∀ x, f (x+v) = f x) : line v (direction f hf v) = 0 := by
  ext x
  rw [lineApply]
  let g := fun t : ℝ => x+t • v
  have c : Continuous g := by unfold g; fun_prop
  have d (t : ℝ) : HasDerivAt g v t := by
    simpa [g] using (((hasDerivAt_id t).smul_const v).const_add x)
  have a (t : ℝ) : HasDerivAt (f ∘ g) (direction f hf v (g t)) t :=
    ((hf.differentiable (by decide) (g t)).hasFDerivAt).comp_hasDerivAt t (d t)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (f':=fun t => direction f hf v (g t)) (fun t _ => a t)
    (((direction f hf v).continuous.comp c).intervalIntegrable 0 1)
  change (∫ t in (0:ℝ)..1, direction f hf v (g t)) = 0
  rw [h]
  simp [g,hp]

theorem derivativesConstant (f : Fin n → E → ℝ) (a : Fin n → ℝ)
    (v : Fin n → E) (hf : ∀ i, ContDiff ℝ 1 (f i))
    (hp : ∀ i x, f i (x+v i) = f i x) (c : ℝ)
    (h : ∀ x, ∑ i, a i • fderiv ℝ (f i) x (v i) = c) : c = 0 := by
  let z := fun i => direction (f i) (hf i) (v i)
  have e : (∑ i, a i • z i) = ContinuousMap.const E c := by
    ext x
    simpa [z,direction] using h x
  have b := congrArg (box (List.ofFn v)) e
  rw [map_sum,boxConstant] at b
  have u (i) : box (List.ofFn v) (a i • z i) = 0 := by
    rw [map_smul,boxKill _ (v i) _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
         (zeroAverage _ (hf i) _ (hp i)),smul_zero]
  rw [sum_eq_zero (fun i _ => u i)] at b
  exact congrArg (fun y : C(E,ℝ) => y 0) b.symm

theorem constantDerivative
    (w : E → ContinuousAlternatingMap ℝ E ℝ (Fin n))
    (hw : ContDiff ℝ 1 w)
    (v : Fin (n+1) → E) (hp : ∀ i x, w (x+v i) = w x)
    (c : ℝ) (h : ∀ x, extDeriv w x v = c) : c = 0 := by
  let f := fun i : Fin (n+1) => fun x => w x (i.removeNth v)
  have g (i) : ContDiff ℝ 1 (f i) :=
    (ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth v)).contDiff.comp hw
  have p (i x) : f i (x+v i) = f i x := by simp only [f,hp]
  apply derivativesConstant f (fun i => (-1:ℝ)^i.val) v g p
  intro x
  have u := h x
  rw [extDeriv_apply (hw.differentiable (by decide) x)] at u
  simpa [f,zsmul_eq_mul] using u

end
end KSTorus
