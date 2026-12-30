import KSFullSigmaBiadd

namespace KSDegree
open Complex KSSeed
noncomputable section

def zeroLine : Line where
  F _ _ := 1
  unit _ _ := one_ne_zero
  cont _ := continuous_const
  add _ _ _ := (one_mul _).symm

theorem zeroClass (a b : Period) : zeroLine.D a b = 0 := by
  apply Line.cancelD
  rw [←zeroLine.direction a b (continuous_const (y:=(0:ℂ))) (continuous_const (y:=(0:ℂ)))
      (fun _ => Complex.exp_zero) (fun _ => Complex.exp_zero) 0]
  simp [Line.cross]

theorem dxMove : displacement X = (1,0) ∧ displacement XI = (I,0) := by
  simp [displacement,X,XI]

theorem dyMove : displacement Y = (0,1) ∧ displacement YI = (0,I) := by
  simp [displacement,Y,YI]

structure Scalar (L : Line) (f : Pair → ℂ) : Prop where
  entire : Differentiable ℂ f
  motion : ∀ a z, f (z+displacement a) = L.F a z * f z

namespace Scalar
variable {L : Line} {f : Pair → ℂ} (h : Scalar L f)

def row (v : ℂ) : Section L.dx (fun z => f (z,v)) where
  entire := h.entire.comp (differentiable_id.prodMk (differentiable_const v))
  A z := L.logF X (z,v)
  B z := L.logF XI (z,v)
  ac := (L.logCont X).comp (continuous_id.prodMk continuous_const)
  bc := (L.logCont XI).comp (continuous_id.prodMk continuous_const)
  real z := by simpa [dxMove.1,L.expLog] using h.motion X (z,v)
  imag z := by simpa [dxMove.2,L.expLog] using h.motion XI (z,v)
  degree z := by simpa [Line.cross,Line.dx,dxMove.1,dxMove.2] using L.crossD X XI (z,v)

def column (u : ℂ) : Section L.dy (fun z => f (u,z)) where
  entire := h.entire.comp ((differentiable_const u).prodMk differentiable_id)
  A z := L.logF Y (u,z)
  B z := L.logF YI (u,z)
  ac := (L.logCont Y).comp (continuous_const.prodMk continuous_id)
  bc := (L.logCont YI).comp (continuous_const.prodMk continuous_id)
  real z := by simpa [dyMove.1,L.expLog] using h.motion Y (u,z)
  imag z := by simpa [dyMove.2,L.expLog] using h.motion YI (u,z)
  degree z := by simpa [Line.cross,Line.dy,dyMove.1,dyMove.2] using L.crossD Y YI (u,z)

include h

theorem bounds (ng : ∃ z, f z ≠ 0) : 0 ≤ L.dx ∧ 0 ≤ L.dy := by
  obtain ⟨⟨u,v⟩,a⟩ := ng
  exact ⟨nonnegative (h.row v) ⟨u,a⟩,nonnegative (h.column u) ⟨v,a⟩⟩

theorem unit (ng : ∃ z, f z ≠ 0) (hd : 2*L.dx+L.dy ≤ 0) (z : Pair) : f z ≠ 0 := by
  obtain ⟨a,b⟩ := h.bounds ng
  obtain ⟨⟨u,v⟩,t⟩ := ng
  have p := noZeros (h.row v) ⟨u,t⟩ (by omega) z.1
  exact noZeros (h.column z.1) ⟨v,p⟩ (by omega) z.2

theorem restrictOrbit (u v : ℂ) (hu : f (u,v) ≠ 0)
    (n : ℕ) (hn : 0<n) (hd : L.dy < (n:ℤ)^2) (a : ℂ) :
    ∃ z : ℂ, ∃ r s : ℤ, (n:ℂ)*z-a = r+s*I ∧ f (u,z) ≠ 0 := by
  obtain ⟨z,hz,hf⟩ := survives (h.column u) ⟨v,hu⟩ n hn hd a
  obtain ⟨r,s,t⟩ := latticeRoot _ hz
  exact ⟨z,r,s,t,hf⟩

end Scalar
end
end KSDegree