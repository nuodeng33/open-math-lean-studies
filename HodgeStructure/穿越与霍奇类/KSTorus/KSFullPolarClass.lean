import KSFullFlat

namespace KSTorus
open KSClifford KSFull
open scoped Matrix Manifold ContDiff
noncomputable section

/-- Invariant alternating four-form data, including the complex type
and the obstruction to a periodic primitive on the universal cover. -/
structure MarkedClass (P : M32) : Prop where
  positive : polarized P
  hodge : Pure₄ (CX P.J) (zL ℂ)
  complex : ∀ x (u : P.TV x), P.realAt x (Complex.I • u) = P.Jᵀ *ᵥ P.realAt x u
  coefficients : ∀ x (z : Fin 4 → P.TV x),
    read₄ (zL ℂ) (cxVec (P.realAt x (z 0))) (cxVec (P.realAt x (z 1)))
     (cxVec (P.realAt x (z 2))) (cxVec (P.realAt x (z 3))) = (P.formAt x z:ℂ)
  integral : ∀ x (z : Fin 4 → P.TV x), (∀ i, P.exp (P.trivial x (z i)) = 0) →
      ∃ n : ℤ, P.formAt x z = n
  nonzero : ∀ x, P.formAt x ≠ 0
  translated : ∀ b x (z : Fin 4 → P.TV x),
    let f := mfderiv 𝓘(ℂ,P.Space) 𝓘(ℂ,P.Space) (fun y => b+y) x
    P.formAt (b+x) (fun i => f (z i)) = P.formAt x z
  lifted : ∀ x (v : Fin 4 → C → ℝ),
    P.formAt (P.exp (P.home x)) (fun i => P.vectorAt (P.home x) (v i)) = invariantZ x v
  closed : extDeriv invariantZ = 0
  noPrimitive : ¬∃ w : (C → ℝ) → Flat C 3, ContDiff ℝ 1 w ∧ periodic w ∧
    ∀ x v, extDeriv w x v = P.formAt (P.exp (P.home x)) (fun i => P.vectorAt (P.home x) (v i))

theorem markedClassOf {P : M32} (h : polarized P) (p : Pure₄ (CX P.J) (zL ℂ)) :
    MarkedClass P :=
  ⟨h,p,P.canonicalComplex,P.complexRead,P.latticeValues,P.neverZero,P.translation,P.expPull,
    markedClass.2.2.1,P.noPeriodicPrimitive⟩

theorem independent {d : ℚ} (hd : 0 < d) (x y : Fin 8 → ℝ) (hx : vDot ℝ d x x = 1)
    (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0) :
    MarkedClass (origin x y hx hy h) :=
  markedClassOf (allPeriods hd x y hx hy h) (typeII (starting d x y hx hy h).1)

def actualTransfer (U P : M32) (w : FourWord) :=
   MarkedClass U ∧ MarkedClass P ∧
   ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ ∃ Z W : KSClifford.Mat ℤ C,
    Q Z = (r:ℚ) • actual.operator w ∧
    (∀ x, induce Z (induce W x) = (r*s) • x) ∧
    (∀ x, induce W (induce Z x) = (r*s) • x) ∧
    Isogeny P U Z ∧ Isogeny U P W ∧
    (r:ℚ)^4 * actual.multiplier w^2 ≠ 0 ∧
    scales (Q Z) ((r:ℚ)^4 * actual.multiplier w^2) targetQ ∧
    (∀ x b (v : P.TV x), U.covector (induce Z x) b
       (mfderiv 𝓘(ℂ,P.Space) 𝓘(ℂ,U.Space) (induce Z) x v) =
        P.covector x (R (Q Z) *ᵥ b) v) ∧
    ∀ x (z : Fin 4 → P.TV x),
      let f := mfderiv 𝓘(ℂ,P.Space) 𝓘(ℂ,U.Space) (induce Z) x
      U.formAt (induce Z x) (fun j => f (z j)) =
        ((r:ℝ)^4 * (actual.multiplier w:ℝ)^2) * P.formAt x z

theorem realize {d : ℚ} {x y : Fin 8 → ℝ} (hx : vDot ℝ d x x = 1)
    (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0)
    {w : FourWord} {u v : VR} {n : VQ} (e : polarLink d x y w u v n) :
    actualTransfer (origin x y hx hy h) (endMark u v e.1.1) w := by
  obtain ⟨a,b,r,s,hr,hs,Z,W,hz,ij,ji,j,c,q,i,_⟩ := compare hx hy h e
  exact ⟨markedClassOf a (typeII (starting d x y hx hy h).1),
    markedClassOf b (typeII e.1.1),r,s,hr,hs,Z,W,hz,ij,ji,i,j,c,q,i.pullbackOne,pullForm i hz⟩

end
end KSTorus
