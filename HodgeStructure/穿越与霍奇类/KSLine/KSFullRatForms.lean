import KSFullRatChern

namespace KSGram
open KSFull KSClifford KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

def withConnection (P : M32) (Z : KSFull.Mat) :=
  descends P Z ∧
  (∀ z : P.Space, ∀ b : ℂ, b ≠ 0 → 0 < hNorm P (overR Z) z b) ∧
  (∀ a z b, hNorm P (overR Z) (z+deck P a) (factor P Z a z*b) = hNorm P (overR Z) z b) ∧
  (∀ z v, HasDerivAt (fun t : ℝ => hermLog P (overR Z) (z+t • v))
    (2 * (handle P (overR Z) z v).re) 0) ∧
  (∀ z v, handle P (overR Z) z (Complex.I • v) = Complex.I * handle P (overR Z) z v) ∧
  (∀ a z (v : Fin 1 → P.Space), fderiv ℝ (factor P Z a) z (v 0) +
    connection P (overR Z) (z+deck P a) v * factor P Z a z =
    factor P Z a z * connection P (overR Z) z v) ∧
  (∀ z, normalized P Z z = periodMatrix P Z) ∧
  (∀ z v, extDeriv (connection P (overR Z)) z v = omega2 *
      Complex.ofReal (read₂ (overR Z) (P.home.symm (v 0)) (P.home.symm (v 1))))

theorem connected {P : M32} {Z : KSFull.Mat} (h : atPoint P (overR Z)) :
    withConnection P Z :=
  ⟨descent h,fun z _ => hNormPositive _ _ z,normRespects h,chernMetric h,
    typeConnection _ _,connectionDeck _ _,matchPeriod h,curvature h⟩

def bundleProduct (P : M32) (c : ℚ → Prop) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (F : I → KSFull.Mat) (w : I → ℚ),
    (∀ i, withConnection P (F i) ∧ c (w i)) ∧ (∃ i, F i ≠ 0) ∧
    ∀ z, (∑ i, (w i:ℝ) • sq4 (normalized P (F i) z)) = zL ℝ

theorem bundleProductIff (P : M32) (c : ℚ → Prop) :
    bundleProduct P c ↔ bySquares (atPoint P) c := by
  constructor
  · rintro ⟨I,inst,F,w,h,_,k⟩
    have a (i) : atPoint P (overR (F i)) := by
      obtain ⟨p,_⟩ := (h i).1.1
      exact p
    refine ⟨I,inst,fun i => overR (F i),w,fun i => ⟨a i,⟨F i,rfl⟩,(h i).2⟩,?_⟩
    simpa only [fun i => normalize (a i) (0:P.Space)] using k 0
  intro d
  obtain ⟨I,inst,F,w,h,n,k⟩ := d.toLines
  have a (i) : atPoint P (overR (F i)) := by
    obtain ⟨p,_⟩ := (h i).1
    exact p
  refine ⟨I,inst,F,w,fun i => ⟨connected (a i),(h i).2⟩,n,?_⟩
  intro z
  simp only [fun i => matchPeriod (a i) z]
  exact k

end
end KSGram
