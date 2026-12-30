module

public import LogRank.ArcGateStem

/-! The transformed slots ignore the empty coefficient. -/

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

omit [Fintype Z] in
theorem mass_clean (f : Coef Z d) (i : Key Z d) :
    massAt i * clean f i = massAt i * f i := by
  by_cases hi : i = empty Z d
  · simp [hi,empty_mass]
  simp [clean,present,hi]

theorem stem_clean (f : Coef Z d) :
    (stem Z d)ᵀ *ᵥ clean f = (stem Z d)ᵀ *ᵥ f := by
  funext i
  rw [single_at,single_at,mass_clean]

theorem forked_clean (f : Coef Z d) :
    (forked Z d)ᵀ *ᵥ clean f = (forked Z d)ᵀ *ᵥ f := by
  funext ⟨a,b⟩
  rw [double_at,double_at]
  simp only [mulVec,dotProduct,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = empty Z d
  · by_cases ha : a = empty Z d
    · simp [ha,empty_mass]
    simp [hi,cut_empty,Jet.one,ha]
  simp [clean,present,hi]

theorem fst_nil (f : Coef Z d) (i : Key Z d) :
    (cut Z d *ᵥ f) (i,empty Z d) = f i := by
  simp [mulVec,dotProduct,cut_right,ite_mul]

theorem snd_nil (f : Coef Z d) (i : Key Z d) :
    (cut Z d *ᵥ f) (empty Z d,i) = f i := by
  simp [mulVec,dotProduct,cut_left,ite_mul]

end GateProof

end LogRank.Square.Fast.Arc
