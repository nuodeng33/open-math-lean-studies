module

public import StructureCompetition.BinaryForms.Arrays

/-! The actual Frobenius pairing, diagonal evaluations and all scaled unit powers on binary arrays. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]} {A : ArrayTensor d}

def frobPair (A B : ArrayTensor d) := ∑ S, A S * B S
def frobSq (A : ArrayTensor d) := frobPair A A
def purePower (d : ℕ) (a b : ℝ) : ArrayTensor d := fun S => a^(d-S.card)*b^S.card
def Pure (d : ℕ) (A : ArrayTensor d) := ∃ a b c : ℝ, a^2+b^2=1 ∧ A=c • purePower d a b

theorem tensor_sub (d : ℕ) (P Q : ℝ[X]) : tensor d (P-Q)=tensor d P-tensor d Q := by
  funext S
  simp only [tensor,Pi.sub_apply,coeff_sub,sub_div]

theorem tensor_scale (d : ℕ) (P : ℝ[X]) (a : ℝ) : tensor d (a • P)=a • tensor d P := by
  funext S
  simp only [tensor,Pi.smul_apply,smul_eq_C_mul,coeff_C_mul,smul_eq_mul,mul_div_assoc]

theorem tensor_pair (d : ℕ) (P Q : ℝ[X]) :
    frobPair (tensor d P) (tensor d Q)=pair d P Q := by
  let f := fun j => P.coeff j / (d.choose j:ℝ) * (Q.coeff j / (d.choose j:ℝ))
  have he := Finset.sum_powerset_apply_card f (x := (Finset.univ : Word d))
  rw [Finset.powerset_univ,Finset.card_univ,Fintype.card_fin] at he
  refine he.trans ?_
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [nsmul_eq_mul]
  unfold f
  field_simp [(weight_pos _ hj).ne']

theorem tensor_frob (d : ℕ) (P : ℝ[X]) : frobSq (tensor d P)=energy d P :=
  tensor_pair d P P

theorem tensor_distance (d : ℕ) (P Q : ℝ[X]) :
    frobSq (tensor d P-tensor d Q)=energy d (P-Q) := by
  rw [←tensor_sub,tensor_frob]

theorem tensor_atom (d : ℕ) (a b : ℝ) : tensor d (atom d a b)=purePower d a b := by
  funext S
  rw [tensor,atom_coeff,mul_div_cancel_right₀ _ (word_weight S)]
  rfl

theorem tensor_eval (d : ℕ) (P : ℝ[X]) (a b : ℝ) :
    frobPair (tensor d P) (purePower d a b)=hom d P a b := by
  rw [←tensor_atom,tensor_pair,pair_atom]

theorem RankOne.tensor (h : RankOne d P) : Pure d (tensor d P) := by
  obtain ⟨a,b,c,hu,rfl⟩ := h
  exact ⟨a,b,c,hu,by rw [tensor_scale,tensor_atom]⟩

theorem RankOne.form (h : RankOne d P) : Form d P := by
  obtain ⟨a,b,c,_,rfl⟩ := h
  exact (atom_form _ _ _).scale _

theorem Pure.preimage (h : Pure d A) : ∃ Q, RankOne d Q ∧ tensor d Q=A := by
  obtain ⟨a,b,c,hu,rfl⟩ := h
  exact ⟨_,⟨a,b,c,hu,rfl⟩,by rw [tensor_scale,tensor_atom]⟩

theorem tensor_pure (hp : Form d P) : Pure d (tensor d P) ↔ RankOne d P := by
  refine ⟨fun h => ?_,RankOne.tensor⟩
  obtain ⟨Q,hq,he⟩ := h.preimage
  rwa [←(tensor_bijective d).injOn hq.form hp he]

end
end StructureCompetition.BinaryForms
