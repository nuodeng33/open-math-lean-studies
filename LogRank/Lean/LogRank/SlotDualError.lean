module

public import LogRank.SlotDualNorm
public import LogRank.SlotDualExpand
public import LogRank.SlotDualRead

/-! A dimension-controlled sensitivity bound for arbitrary entrywise perturbations, including responses varying within one fiber. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick SlotEntropy PairLaw
open scoped Kronecker
variable {D T : Type} {s t ε Γ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype D]
  {a : X → D → ℝ} {b₀ : Y → D → ℝ} {P : Matrix X I ℝ} {Q : Matrix Y J ℝ}
  {L : Matrix (D × I) X ℝ} {H : Matrix I X ℝ}
  {N : Matrix (D × J) Y ℝ} {B : Matrix J Y ℝ}
variable {F G : X → Y → ℝ}

theorem perturb (hp : mass P = 1) (hq : mass Q = 1)
    (hl : PolarTest Lᵀ) (hh : PolarTest Hᵀ) (hb : PolarTest Bᵀ) (hn : PolarTest Nᵀ)
    (he : 0 ≤ ε) (hf : ∀ x y, |F x y-G x y| ≤ ε) :
    SlotDual.test P Q L B H N F - SlotDual.test P Q L B H N G ≤
      ε * √(Fintype.card D:ℝ) := by
  let f := SlotDual.read P L H
  let g := SlotDual.read Q N B
  rw [expand,expand,← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (read_total hp hl hh) he)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro x _
  rw [← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (read_bound hq hn hb (f x)) he)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro y _
  change F x y * (f x ⬝ᵥ g y) - G x y * (f x ⬝ᵥ g y) ≤ ε * |g y ⬝ᵥ f x|
  rw [← sub_mul,dotProduct_comm (g y)]
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right (hf x y) (abs_nonneg _)))

theorem affordable (h : Lift F P Q t) (ht : 0 ≤ t) :
    nuclear (twist F (batch P) (batch Q)) ≤ t := by
  obtain ⟨Z,_,L,R,hL,hR,hs⟩ := h
  let A : Matrix (X × Y) Z ℝ := Matrix.of fun p => L p.1 p.2
  let C : Matrix (X × Y) Z ℝ := Matrix.of fun p => R p.2 p.1
  have hx : twist F P Q = A*Cᵀ := by
    ext ⟨i,j⟩ ⟨x,y⟩
    exact (hs i y j x).symm
  rw [twist_form,hx,← batch_prod]
  apply le_of_sq_le_sq _ ht
  rw [sq t]
  apply (nuclear_charge _ _).trans
  rw [mass_trans]
  exact mul_le_mul (uniform_mass ht fun p => hL p.1 p.2)
    (uniform_mass ht fun p => hR p.2 p.1) (mass_nn _) ht

end LogRank.SlotDual
