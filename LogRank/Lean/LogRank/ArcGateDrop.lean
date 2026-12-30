module

public import LogRank.ArcGateWeave
public import LogRank.ArcGateTrim

/-! Terms in which one of the two output positions has only one contributing word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

namespace GateProof

theorem weave_dropR (S : Bi Z d) (f g : Coef Z d) (i j : Key Z d) :
    weave (dropR Z d) S (cut Z d *ᵥ f) (cut Z d *ᵥ g) (i,j) =
      ∑ b, ∑ e, massAt i * S j (b,e) * ((cut Z d *ᵥ f) (i,b) * g e) := by
  simp [weave,dropR,Fintype.sum_prod_type,diagonal_apply,ite_mul,
    sum_ite_irrel,snd_nil]

theorem weave_dropL (S : Bi Z d) (f g : Coef Z d) (i j : Key Z d) :
    weave (dropL Z d) S (cut Z d *ᵥ f) (cut Z d *ᵥ g) (i,j) =
      ∑ b, ∑ e, massAt i * S j (b,e) * (f b * (cut Z d *ᵥ g) (i,e)) := by
  simp [weave,dropL,Fintype.sum_prod_type,diagonal_apply,ite_mul,
    sum_ite_irrel,snd_nil]

theorem weave_LL (f g : Coef Z d) :
    weave (dropL Z d) (dropL Z d) (cut Z d *ᵥ clean f) (cut Z d *ᵥ clean g) = 0 := by
  funext ⟨i,j⟩
  rw [weave_dropL]
  simp [dropL,ite_mul,mul_ite,sum_ite_irrel,clean_nil]

theorem weave_RR (f g : Coef Z d) :
    weave (dropR Z d) (dropR Z d) (cut Z d *ᵥ clean f) (cut Z d *ᵥ clean g) = 0 := by
  funext ⟨i,j⟩
  rw [weave_dropR]
  simp [dropR,ite_mul,mul_ite,clean_nil]

theorem weave_RL (f g : Coef Z d) :
    weave (dropR Z d) (dropL Z d) (cut Z d *ᵥ f) (cut Z d *ᵥ g) =
      Moment.tens ((stem Z d)ᵀ *ᵥ f) ((stem Z d)ᵀ *ᵥ g) := by
  funext ⟨i,j⟩
  rw [weave_dropR]
  simp [dropL,ite_mul,mul_ite,sum_ite_irrel,diagonal_apply,fst_nil,Moment.tens,single_at]
  ring

end GateProof

end LogRank.Square.Fast.Arc
