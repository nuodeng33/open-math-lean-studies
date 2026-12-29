module

public import LogRank.RootSelectMeasure

/-! The price of an arbitrary individual correction is the residual of a finite-dimensional graph. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open StatePick Real BinaryGrowth Angle RootPrice
variable {t c s ε δ l : ℝ}

variable [Fintype I] [Fintype U] {a : I → ℝ} {P : Matrix I U ℝ}

def pad (I U : Type) : Matrix (I ⊕ U) I ℝ :=
  Matrix.of fun k j => Sum.elim (fun i => (1 : Matrix I I ℝ) i j) (fun _ => 0) k

def graph (a : I → ℝ) (P : Matrix I U ℝ) (s : ℝ) : Matrix (I ⊕ U) I ℝ :=
  Matrix.of fun k j => Sum.elim
    (fun i => (diagonal (fun i => √(a i))) i j)
    (fun u => -(√s)⁻¹ * (a j * P j u)) k

def weightedVec (a b : I → ℝ) (i : I) := √(a i) * b i

omit [Fintype U] in
theorem padVec (z : I → ℝ) :
    pad I U *ᵥ z = Sum.elim z (fun _ => 0) := by
  funext k
  cases k with
  | inl i => exact congrFun (one_mulVec z) i
  | inr j => simp [pad,mulVec,dotProduct]

theorem padCost (z : I → ℝ) : Moment.test (pad I U) z = z ⬝ᵥ z := by
  rw [Moment.test,padVec,dotProduct,Fintype.sum_sum_type]
  simp [dotProduct]

omit [Fintype U] in
theorem graphVec (P : Matrix I U ℝ) (a b : I → ℝ) (s : ℝ) :
    graph a P s *ᵥ b =
      Sum.elim (weightedVec a b) (fun u => -(√s)⁻¹ * imageVec a P b u) := by
  funext k
  cases k with
  | inl i =>
    change ((diagonal (fun j => √(a j))) *ᵥ b) i = √(a i) * b i
    rw [mulVec_diagonal]
  | inr u =>
    simp only [graph,mulVec,of_apply,Sum.elim_inr,dotProduct,imageVec,RootPrice.frame,mul_sum]
    exact sum_congr rfl fun j _ => by ring

omit [Fintype U] in
theorem add_graph (P : Matrix I U ℝ) (a b v : I → ℝ) (t : ℝ) :
    pad I U *ᵥ weightedVec a b + graph a P t *ᵥ (v-b) =
      Sum.elim (weightedVec a v)
        (fun u => (√t)⁻¹ * (imageVec a P b - imageVec a P v) u) := by
  rw [padVec,graphVec]
  funext k
  cases k with
  | inl i =>
    simp only [Pi.add_apply,Sum.elim_inl,weightedVec,Pi.sub_apply]
    ring
  | inr u =>
    simp only [Pi.add_apply,Sum.elim_inr,Pi.sub_apply,imageVec,RootPrice.frame,
      sub_mul,sum_sub_distrib]
    ring

theorem norm_graph (ha : ∀ i, 0 ≤ a i) (ht : 0 < t)
    (P : Matrix I U ℝ) (b v : I → ℝ) :
    let d := pad I U *ᵥ weightedVec a b + graph a P t *ᵥ (v-b)
    d ⬝ᵥ d = RootPrice.price a P t b v := by
  dsimp only
  rw [add_graph,dotProduct,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,RootPrice.price,dotProduct,weightedVec]
  rw [add_comm,Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun u _ => by rw [← sq,mul_pow,inv_pow,Real.sq_sqrt ht.le,sq]
  exact sum_congr rfl fun i _ => by rw [← sq,mul_pow,Real.sq_sqrt (ha i)]

end LogRank.RootSelect
