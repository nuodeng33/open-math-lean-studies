module

public import LogRank.ArcGateDrop

/-! Keep the order of the letters in both mixed products and the double merge. -/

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

theorem liftL_at (M : Bi Z d) (X : Duo Z d → ℝ) (y : Coef Z d) (i j : Key Z d) :
    (liftL M *ᵥ Moment.tens X y) (i,j) =
    ∑ b, ∑ e, M j (b,e) * (X (i,b) * y e) := by
  simp [liftL,mulVec,dotProduct,Moment.tens,Fintype.sum_prod_type,ite_mul,sum_ite_irrel]

theorem liftR_at (M : Bi Z d) (x : Coef Z d) (Y : Duo Z d → ℝ) (i j : Key Z d) :
    (liftR M *ᵥ Moment.tens x Y) (i,j) =
    ∑ b, ∑ e, M j (b,e) * (x b * Y (i,e)) := by
  simp [liftR,mulVec,dotProduct,Moment.tens,Fintype.sum_prod_type,ite_mul,sum_ite_irrel]

theorem weave_RS (f g : Coef Z d) :
    weave (dropR Z d) (shared (stem Z d)) (cut Z d *ᵥ f) (cut Z d *ᵥ g) =
      liftL (Arc.link Z d) *ᵥ Moment.tens
        ((forked Z d)ᵀ *ᵥ f) ((stem Z d)ᵀ *ᵥ g) := by
  funext ⟨i,j⟩
  rw [weave_dropR,liftL_at]
  refine sum_congr rfl fun b _ => sum_congr rfl fun e _ => ?_
  rw [double_at,single_at,← read_link]
  ring

theorem weave_LS (f g : Coef Z d) :
    weave (dropL Z d) (shared (stem Z d)) (cut Z d *ᵥ f) (cut Z d *ᵥ g) =
      liftR (Arc.link Z d) *ᵥ Moment.tens
        ((stem Z d)ᵀ *ᵥ f) ((forked Z d)ᵀ *ᵥ g) := by
  funext ⟨i,j⟩
  rw [weave_dropL,liftR_at]
  refine sum_congr rfl fun b _ => sum_congr rfl fun e _ => ?_
  rw [double_at,single_at,← read_link]
  ring

theorem weave_SS (f g : Coef Z d) :
    weave (shared (stem Z d)) (shared (stem Z d)) (cut Z d *ᵥ f) (cut Z d *ᵥ g) =
      liftBoth (Arc.link Z d) *ᵥ Moment.tens
        ((forked Z d)ᵀ *ᵥ f) ((forked Z d)ᵀ *ᵥ g) := by
  funext ⟨i,j⟩
  rw [weave]
  change _ = ∑ q, liftBoth _ _ q * Moment.tens _ _ q
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun ⟨a,b⟩ _ => sum_congr rfl fun ⟨c,e⟩ _ => ?_
  simp only [liftBoth,of_apply,Moment.tens,double_at,← read_link]
  ring

end GateProof

end LogRank.Square.Fast.Arc
