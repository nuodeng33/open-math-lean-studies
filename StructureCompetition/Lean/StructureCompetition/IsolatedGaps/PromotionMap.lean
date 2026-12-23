module

public import StructureCompetition.IsolatedGaps.RecoverRows

/-! A square parameter map for both promotions, adjoining a single auxiliary column at level six. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

abbrev ParamSpace (l : Level) := Space l × Twelve

def chosenP (l : Level) (σ : Side) (x : Space l) :=
  normal l x.1 (fifth l x) σ.code

def initialD (P : Prefix) :=
  P.T + (1+X+C 2*X^2+X^4+P.H)

def factor (P : Prefix) (v : Twelve) := initialD P + combination (dColumn P) v
def extraRead (l : Level) (P : Prefix) (v : Twelve) := combination (wColumn l P) v

def promoted (l : Level) (σ : Side) (u : ParamSpace l) :=
  encode l 1 u.1 * factor (chosenP l σ u.1) u.2 + extraRead l (chosenP l σ u.1) u.2

def targetMap (l m : Level) (σ : Side) (u : ParamSpace l) :=
  decode m (promoted l σ u)

def basePoint (l : Level) (σ : Side) : ParamSpace l :=
  (decode l (seedQ l σ),0)

lemma seed_decode (l : Level) (σ : Side) :
    (basePoint l σ).1.1 = 1 ∧ fifth l (basePoint l σ).1 = (parG l σ:ℝ) := by
  have h := encode_head l 1 (basePoint l σ).1
  have he : encode l 1 (basePoint l σ).1 = seedQ l σ := (seed_head l σ).encode_decode
  rw [he] at h
  exact ⟨h.2.1.symm.trans (seed_head l σ).2.1,h.2.2.2.symm.trans (seed_head l σ).2.2.2⟩

lemma seed_prefix (l : Level) (σ : Side) :
    chosenP l σ (basePoint l σ).1 = witnessPrefix l σ := by
  rw [chosenP,(seed_decode l σ).1,(seed_decode l σ).2,witnessPrefix]

lemma base_value (l : Level) (σ : Side) :
    promoted l σ (basePoint l σ) = seedQ l σ*seedD l σ := by
  have he : encode l 1 (basePoint l σ).1 = seedQ l σ := (seed_head l σ).encode_decode
  rw [promoted,he,seed_prefix,factor,extraRead,show (basePoint l σ).2 = 0 by rfl,
    combination_zero,combination_zero,add_zero,add_zero]
  rfl

lemma factor_mem (P : Prefix) (v : Twelve) : factor P v - P.T ∈ P.U := by
  have hm : 1+X+C 2*X^2+X^4+P.H ∈ P.U :=
    P.U.add_mem (early_le_U _ (early.add_mem (early.add_mem (early.add_mem early_one early_X)
    (mul_C_mem _ early_X2)) early_X4)) (H_mem _)
  rw [factor,initialD,add_assoc,add_sub_cancel_left]
  exact P.U.add_mem hm (combination_mem (column_d_mem P) v)

lemma factor_block (P : Prefix) (v : Twelve) : MonicBlock 3 (factor P v) := by
  have hp := P.head_aligned (factor_mem P v)
  have h := add_block P.topBlock hp (by decide)
  rwa [add_sub_cancel] at h

lemma factor_log (P : Prefix) (v : Twelve) : logDrops 12 (factor P v) = logDrops 12 P.T :=
  logDrops_eq (k := 2) (by decide) (P.head_aligned (factor_mem _ _))

end

end StructureCompetition.IsolatedGaps
