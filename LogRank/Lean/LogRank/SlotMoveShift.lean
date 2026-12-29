module

public import LogRank.SlotMoveFactors

/-! Averaging over hidden coordinates converts the original masks to square roots at the same price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMove

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick
variable {s t ρ : ℝ}

variable [Fintype I] [Fintype J] [Fintype Z] [Fintype U] [Fintype V]

def stack (R : A → Matrix I I ℝ) : Matrix A (I × I) ℝ :=
  Matrix.of fun i => vector (R i)

theorem stack_dot (R : A → Matrix I I ℝ) (a b : A) :
    stack R a ⬝ᵥ stack R b = (R a * (R b)ᵀ).trace :=
  vector_dot (R a) (R b)

omit [Fintype I] in
theorem batch_cov (M : Matrix U I ℝ) :
    (batch M)ᵀ * batch M = (Fintype.card U : ℝ)⁻¹ • (Mᵀ * M) := by
  rw [batch,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,
    inv_pow,Real.sq_sqrt (by positivity)]

theorem mirror {F : X → Y → ℝ} {P : Matrix X I ℝ} {Q : Matrix Y J ℝ}
    (h : Lift F P Q t) : Lift (Function.swap F) Q P t := by
  obtain ⟨K,_,u,v,hu,hv,he⟩ := h
  refine ⟨K,inferInstance,v,u,hv,hu,?_⟩
  intro i y j x
  rw [dotProduct_comm,he,Function.swap,dotProduct_comm (Q x),dotProduct_comm (P j)]
  ring

/-- The auxiliary index U has uniform law and is not communicated.
The reindexings e may include repetitions or depend on the coordinate. -/
theorem shift {F : X → Y → ℝ} {P : Matrix X I ℝ} {Q : Matrix Y J ℝ}
    {G : A → Y → ℝ} (e : A → U → X) {R : A → Matrix I I ℝ}
    (h : Lift F P Q t) (ht : 0 ≤ t)
    (hp : ∀ a, (R a).PosSemidef)
    (hr : ∀ a, R a * R a = (Fintype.card U : ℝ)⁻¹ •
      ((P.submatrix (e a) id)ᵀ * (P.submatrix (e a) id)))
    (hf : ∀ a u y, F (e a u) y = G a y) :
    Lift G (stack R) Q t := by
  let M := fun a => P.submatrix (e a) id
  choose L hL he using fun a => factor (batch (M a)) (hp a) ((hr a).trans (batch_cov _).symm)
  obtain ⟨K,_,u,v,hu,hv,hh⟩ := h
  let C : A → Y → Matrix U K ℝ := fun a j => Matrix.of fun r => u (e a r) j
  let D : A → Y → Matrix U K ℝ := fun x y => (v y).submatrix (e x) id
  refine ⟨I × K,inferInstance,
    fun a => Matrix.of fun j => carry (L a) (C a j),
    fun y => Matrix.of fun x => carry (L x) (D x y),
    fun a j => carry_bound (hL a) (A := C a j) ht (fun r => hu (e a r) j),
    fun y x => carry_bound (hL x) (A := D x y) ht (fun r => hv y (e x r)),?_⟩
  intro a y j x
  have h' (r l : U) : C a j r ⬝ᵥ D x y l = G a y * (Q j ⬝ᵥ Q y) * (M a r ⬝ᵥ M x l) := by
    change u (e a r) j ⬝ᵥ v y (e x l) = _ * (P (e a r) ⬝ᵥ P (e x l))
    rw [hh,hf,dotProduct_comm (P (e x l))]
  change carry (L a) (C a j) ⬝ᵥ carry (L x) (D x y) = _
  rw [carry_dot (L a) (L x) h',carry,carry,he,he,dotProduct_comm (vector (R a))]
  rfl

end LogRank.SlotMove
