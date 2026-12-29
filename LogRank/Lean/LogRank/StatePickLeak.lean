module

public import LogRank.StatePickNorm

/-! The opposite answers may have nonzero responses with arbitrary rank. Only the joint normalization of their factorization is charged. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

open Abundant
variable {a p j : ℕ} {f : X → Y → Bool} {z : Matrix X Z ℝ} {S T U : Finset X}

variable {P : X → Finset Y} [Fintype I]

omit [Fintype X] in
theorem from_pair {A : Matrix ↥S Z ℝ} {B : Matrix ↥S I ℝ} {C : Matrix ↥U I ℝ}
    (ht : 0 ≤ t) (hs : S.Nonempty) (ha : ∀ i, A i ⬝ᵥ A i ≤ t)
    (hh : ∀ i : S, 3/4 ≤ A i ⬝ᵥ z i)
    (hb : ∀ i, B i ⬝ᵥ B i ≤ t) (hc : ∀ j, t*(C j ⬝ᵥ C j) ≤ 1/16)
    (he : ∀ i : S, ∀ j : U, A i ⬝ᵥ z j = B i ⬝ᵥ C j) :
    Trial z t S U := by
  let _ := hs.to_subtype
  refine ⟨↥S,inferInstance,batch A,uniform_mass ht ha,?_⟩
  rw [← batch_rows,← batch_rows]
  have hh' := uniform_hit (A := A) (B := rows z S) hh
  have hl := light_pair ht hb hc
  have h₀ : A * (rows z U)ᵀ = B*Cᵀ := by
    ext i j
    exact he i j
  have h₁ : batch A * (batch (rows z U))ᵀ = batch B * (batch C)ᵀ := by
    simp only [batch,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,h₀]
  rw [h₁]
  linarith only [hh',hl]

omit [Fintype X] [Fintype Y] in
theorem from_local {R : Matrix X I ℝ}
    (ht : 0 ≤ t) (hr : ∀ i, t*(R i ⬝ᵥ R i) ≤ 1/16)
    (hp : ∀ x y, y ∈ P x → ∃ (a : Z → ℝ) (b : I → ℝ),
      a ⬝ᵥ a ≤ t ∧ b ⬝ᵥ b ≤ t ∧ 3/4 ≤ a ⬝ᵥ z x ∧
        ∀ i, f i y ≠ f x y → a ⬝ᵥ z i = b ⬝ᵥ R i) :
    Tests f z P t := by
  intro y w S U hs _ he hu
  choose a b hv using fun i : S => hp i y (he i i.property).1
  apply from_pair (A := Matrix.of a) (B := Matrix.of b) (C := rows R U) ht hs
    (fun i => (hv i).1) (fun i => (hv i).2.2.1) (fun i => (hv i).2.1) (fun j => hr j)
  intro i j
  exact (hv i).2.2.2 j (by rw [(he i i.property).2];exact hu j j.property)

end LogRank.StatePick
