module

public import LogRank.PairBlockLift

/-! A sign readout supplies the rare-color indicator or its centered version with only an additive unit of cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairBlock

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw PairBand PairMoment
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]

variable {D v b₀ : Matrix X J ℝ} {E u a₀ : Matrix Y I ℝ}
  {A : Matrix Y Z ℝ} {B : Matrix X Z ℝ} {P : Matrix J J ℝ} {Q : Matrix I I ℝ}

theorem dot_cross (z z' : I → ℝ) (v v' : J → ℝ) (u u' : Z → ℝ) :
    (Sum.elim u (tens z v)) ⬝ᵥ (Sum.elim u' (tens z' v')) =
      (u ⬝ᵥ u') + (z ⬝ᵥ z')*(v ⬝ᵥ v') := by
  rw [dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Sum.elim_inl,Sum.elim_inr,tens,dotProduct,Finset.sum_mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype X] [Fintype Y] in
section
variable {f : X → Y → Bool} {F : X → Y → ℝ} {w : Bool}

theorem Lift.affine (h : Lift F b₀ a₀ c) (hu : ∀ y, a₀ y ⬝ᵥ a₀ y = 1)
    (hv : ∀ x, b₀ x ⬝ᵥ b₀ x = 1) {d e : ℝ} (hd : d^2 ≤ 1) (he : e^2 ≤ 1) :
    Lift (fun i y => d*F i y+e) b₀ a₀ (c+1) := by
  obtain ⟨Z,_,R,T,hR,hT,hc⟩ := h
  let L := fun i => Matrix.of fun j => Sum.elim (R i j) (tens (a₀ j) (b₀ i))
  let W := fun y => Matrix.of fun x => Sum.elim (d • T y x) (tens (e • a₀ y) (b₀ x))
  have ldef (i : X) (j : Y) : L i j = Sum.elim (R i j) (tens (a₀ j) (b₀ i)) := rfl
  have wdef (y : Y) (x : X) : W y x = Sum.elim (d • T y x) (tens (e • a₀ y) (b₀ x)) := rfl
  refine ⟨Z ⊕ I × J,inferInstance,L,W,?_,?_,?_⟩
  · intro i j
    simp only [ldef,dot_cross,hu,hv,mul_one]
    exact add_le_add_left (hR i j) _
  · intro y x
    simp only [wdef,dot_cross,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,hu,hv,mul_one]
    linarith only [he,hT y x,mul_le_of_le_one_left (nn (T y x)) hd]
  intro i y j x
  simp only [ldef,wdef,dot_cross,dotProduct_smul,smul_eq_mul,hc]
  rw [dotProduct_comm (b₀ i)]
  ring

theorem Lift.colors (h : Lift (fun i y => Paths.signed f i y) b₀ a₀ c) (hu : ∀ y, a₀ y ⬝ᵥ a₀ y = 1)
    (hv : ∀ x, b₀ x ⬝ᵥ b₀ x = 1) (w : Bool) (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    Lift (fun i y => hit f w i y - p) b₀ a₀ (c+1) := by
  let d : ℝ := if w then 1/2 else -1/2
  have he : (fun i y => hit f w i y - p) =
      (fun i y => d*Paths.signed f i y + (1/2-p)) := by
    funext i y
    cases w <;> cases hf : f i y <;> norm_num [hit,Paths.signed,hf,d] <;> ring
  rw [he]
  exact h.affine hu hv (by unfold d; split <;> norm_num) (by nlinarith)

end

end LogRank.PairBlock
