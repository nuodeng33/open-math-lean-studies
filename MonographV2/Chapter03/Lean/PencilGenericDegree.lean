import PencilScaledGeneric
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {E:Type} [Field E] [Algebra ℚ E]

def splitFiber (f:Fin 31→PolySource) (g:E→(Fin 31→E)→Fin 31→E)
    (h:∀ z i,pointEval (augFamily f) z i.succ=g (z 0) (fun j=>z j.succ) i)
    (y:Fin 32→E) :
    {z:Fin 32→E // pointEval (augFamily f) z=y} ≃
      Points (g (y 0)) (fun i=>y i.succ) where
  toFun z:=⟨fun i=>z.val i.succ,by
    funext i
    have h0:z.val 0=y 0 := (augPoint_zero f z.val).symm.trans (congrFun z.property 0)
    rw [←h0,←h]
    exact congrFun z.property i.succ⟩
  invFun x:=⟨Fin.cons (y 0) x.val,by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · rw [augPoint_zero,Fin.cons_zero]
    · rw [h]
      simpa only [Fin.cons_zero,Fin.cons_succ] using congrFun x.property j⟩
  left_inv z:=by
    have h0:z.val 0=y 0 := (augPoint_zero f z.val).symm.trans (congrFun z.property 0)
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact h0.symm
    · rfl
  right_inv x:=by
    apply Subtype.ext
    funext i
    rfl

lemma Fpoint (x:Fin 31→E) : pointEval originalFpoly x=OrderedB.values (AffineB.F x) := by
  exact AffineB.φ_eval x
lemma Gpoint (x:Fin 31→E) : pointEval actualG0Family x=G₀ x := by
  have H:=map_G (MvPolynomial.aeval x).toRingHom (MvPolynomial.X:Fin 31→P31)
  have hx:(MvPolynomial.aeval x).toRingHom ∘ (MvPolynomial.X:Fin 31→P31)=x := by
    funext i;exact MvPolynomial.aeval_X _ _
  rw [hx] at H
  exact H

def firstFiber (y:Fin 32→E) (hy:y 0≠0) :
    {z:Fin 32→E // pointEval (augFamily familyOne) z=y} ≃
    {x:Fin 31→E // pointEval originalFpoly x=scale dst₁ (y 0) (fun j=>y j.succ)} :=
  (splitFiber familyOne scaledMap₁ aug_familyOne_eval y).trans
    ((generic₁ (Units.mk0 (y 0) hy) (fun j=>y j.succ)).trans
      (Equiv.subtypeEquiv (Equiv.refl _) (fun x=>by rw [Fpoint]; rfl)))
def secondFiber (y:Fin 32→E) (hy:y 0≠0) :
    {z:Fin 32→E // pointEval (augFamily familyTwo) z=y} ≃
    {x:Fin 31→E // pointEval actualG0Family x=scale dst₂ (y 0) (fun j=>y j.succ)} :=
  (splitFiber familyTwo scaledMap₂ aug_familyTwo_eval y).trans
    ((generic₂ (Units.mk0 (y 0) hy) (fun j=>y j.succ)).trans
      (Equiv.subtypeEquiv (Equiv.refl _) (fun x=>by rw [Gpoint];rfl)))

def genericY : Fin 32→AlgebraicClosure (L 32) := algebraMap (L 32) _ ∘ vars 32
lemma genericY_independent : AlgebraicIndependent ℚ genericY := by
  exact (labels_independent (MvPolynomial.X:Fin 32→P 32) (MvPolynomial.algebraicIndependent_X (Fin 32) ℚ)).map' (f:=IsScalarTower.toAlgHom ℚ (L 32) (AlgebraicClosure (L 32))) (algebraMap (L 32) _).injective

theorem augmented_first_degree :
    Module.finrank (K (augFamily familyOne)) (L 32)=OrderedB.N := by
  let y := genericY
  have hy : AlgebraicIndependent ℚ y := genericY_independent
  rw [← geometric_card _ (aug_independent familyOne familyOne_injective) y hy,
    Nat.card_congr (firstFiber y (hy.ne_zero 0)),
    geometric_card originalFpoly originalF_independent _ (independent_tail_scale dst₁ y hy),
    originalF_degree_eq_N]

theorem augmented_second_degree :
    Module.finrank (K (augFamily familyTwo)) (L 32)=Module.finrank (K actualG0Family) (L 31) := by
  let y := genericY
  have hy : AlgebraicIndependent ℚ y := genericY_independent
  rw [← geometric_card _ (aug_independent familyTwo familyTwo_injective) y hy,
    Nat.card_congr (secondFiber y (hy.ne_zero 0)),
    geometric_card actualG0Family actualG0_independent _ (independent_tail_scale dst₂ y hy)]
#print axioms augmented_first_degree
#print axioms augmented_second_degree
end
end MultiplicationBudget.BReflection.Semilinear
