import KSFullStokes

namespace KSTorus
open KSFull
noncomputable section

variable {N : Type*} [Fintype N] {n : ℕ}

abbrev Flat (N : Type*) [Fintype N] (n : ℕ) :=
  ContinuousAlternatingMap ℝ (N → ℝ) ℝ (Fin n)

def periodic (w : (N → ℝ) → Flat N n) :=
   ∀ x (a : N → ℤ), w (x+lattice a) = w x

def primitiveOn (W : (N → ℝ) → Flat N (n+1)) :=
   ∃ w : (N → ℝ) → Flat N n, ContDiff ℝ 1 w ∧ periodic w ∧ extDeriv w = W

theorem constantClosed (F : Flat N n) :
    extDeriv (fun _ : N → ℝ => F) = 0 := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply]

theorem constantPeriodic (F : Flat N n) : periodic (fun _ => F) := fun _ _ => rfl

theorem constantTest (F : Flat N (n+1))
    (h : primitiveOn (fun _ => F)) (v : Fin (n+1) → N → ℤ) :
    F (fun i => lattice (v i)) = 0 := by
  obtain ⟨w,hw,hp,h⟩ := h
  exact constantDerivative w hw (fun i => lattice (v i)) (fun i x => hp x (v i)) _
    (fun x => by rw [h])

theorem constantVanish (F : Flat N (n+1)) (h : primitiveOn (fun _ => F)) : F = 0 := by
  classical
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply (Pi.basisFun ℝ N).ext_alternating
  intro v _
  let a := fun i : Fin (n+1) => fun j : N => (if v i=j then 1 else 0:ℤ)
  have e (i : Fin (n+1)) : lattice (a i) = Pi.basisFun ℝ N (v i) := by
    funext j
    by_cases t : v i=j <;> simp [a,lattice,Pi.basisFun_apply,t,Ne.symm]
  have z := constantTest F h a
  simp only [e] at z
  exact z

theorem differentClasses (F G : Flat N (n+1)) :
    primitiveOn (fun _ => F-G) ↔ F = G := by
  constructor
  · intro e
    exact sub_eq_zero.mp (constantVanish _ e)
  rintro rfl
  simp only [sub_self]
  exact ⟨fun _ => 0,contDiff_const,constantPeriodic _,constantClosed _⟩

def invariantZ (_ : C → ℝ) : Flat C 4 := formFour

theorem markedClass :
    ContDiff ℝ 1 invariantZ ∧ periodic invariantZ ∧ extDeriv invariantZ = 0 ∧
      ¬primitiveOn invariantZ := by
  refine ⟨contDiff_const,constantPeriodic _,constantClosed _,?_⟩
  intro e
  have q : formFour = 0 := constantVanish _ e
  have z := Mark.neverZero (⟨(fibre ℝ).rotation cp cq,
    (fibre ℝ).complex _ _ centerFrame.1.1 centerFrame.1.2.1 centerFrame.1.2.2⟩ : M32) 0
  apply z
  rw [Mark.formAt,q]
  rfl

end
end KSTorus
