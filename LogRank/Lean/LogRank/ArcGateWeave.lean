module

public import LogRank.ArcGateStem

/-! Expand the positive two-slot coefficient by splitting both input words independently. -/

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

def weave (R S : Bi Z d) (X Y : Duo Z d → ℝ) : Duo Z d → ℝ :=
  fun ij => ∑ p : Duo Z d, ∑ q : Duo Z d,
    (R ij.1 (p.1,q.1) * S ij.2 (p.2,q.2)) * (X p * Y q)

theorem weave_concat (h : Fits f g) :
    (forked Z d)ᵀ *ᵥ concat (clean f) (clean g) =
    weave ((stem Z d)ᵀ * merge Z d) ((stem Z d)ᵀ * merge Z d)
      (cut Z d *ᵥ clean f) (cut Z d *ᵥ clean g) := by
  have hc : Fits (clean f) (clean g) := by
    intro a b ha hb
    exact h _ _ (fun e => ha (by simp [clean,e])) (fun e => hb (by simp [clean,e]))
  funext ⟨a,b⟩
  rw [double_at,hc.cut,weave,stem_eq,diagonal_transpose]
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,Finset.mul_sum,
    Moment.tens,pairMerge,of_apply,diagonal_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

def dropR (Z : Type) (d : ℕ) : Bi Z d := Matrix.of fun i p =>
  if p.2 = empty Z d then diagonal massAt p.1 i else 0

def dropL (Z : Type) (d : ℕ) : Bi Z d := Matrix.of fun i p =>
  if p.1 = empty Z d then diagonal massAt p.2 i else 0

theorem branches (Z : Type) [Fintype Z] (d : ℕ) :
    (stem Z d)ᵀ * merge Z d = dropR Z d + dropL Z d + shared (stem Z d) := by
  ext i ⟨a,b⟩
  rw [branch_entry _ _ (zero_stem i),Matrix.add_apply,Matrix.add_apply,
    dropR,dropL,of_apply,of_apply,stem_eq]

theorem weave_addL (R S T : Bi Z d) (X Y : Duo Z d → ℝ) :
    weave (R + S) T X Y = weave R T X Y + weave S T X Y := by
  funext i
  simp only [weave,Matrix.add_apply,add_mul,sum_add_distrib,Pi.add_apply]

theorem weave_addR (R S T : Bi Z d) (X Y : Duo Z d → ℝ) :
    weave R (S + T) X Y = weave R S X Y + weave R T X Y := by
  funext i
  simp only [weave,Matrix.add_apply,mul_add,add_mul,sum_add_distrib,Pi.add_apply]

theorem weave_swap (R S : Bi Z d) (f g : Coef Z d) (i j : Key Z d) :
    weave R S (cut Z d *ᵥ f) (cut Z d *ᵥ g) (i,j) =
    weave S R (cut Z d *ᵥ f) (cut Z d *ᵥ g) (j,i) := by
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ⟨a,b⟩ => ?_
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ⟨c,e⟩ => ?_
  simp only [Equiv.prodComm_apply,Prod.swap,mulVec,dotProduct]
  rw [mul_comm (R _ _) (S _ _)]
  congr 2
  · exact sum_congr rfl fun _ _ => congrArg (· * _) (cut_swap _ _ _)
  · exact sum_congr rfl fun _ _ => congrArg (· * _) (cut_swap _ _ _)

end GateProof

end LogRank.Square.Fast.Arc
