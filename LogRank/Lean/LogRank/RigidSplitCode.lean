module

public import LogRank.HaloDegreeStep
public import Mathlib.Data.Finset.Powerset

/-! Coordinates for the square of a linear combination of sign
columns. A single slot records all diagonal products. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers.Split

open Finset Matrix Module

variable {X : Type} {s : ℕ}

abbrev Slot (s : ℕ) := Option ↥(powersetCard 2 (univ : Finset (Fin s)))

theorem slot_count (s : ℕ) : Fintype.card (Slot s) = 1 + s.choose 2 := by
  simp only [Slot,Fintype.card_option,Fintype.card_coe,card_powersetCard,card_univ,
    Fintype.card_fin,Nat.add_comm]

def slot (i j : Fin s) : Slot s :=
  if h : i = j then none else
    some ⟨{i,j},mem_powersetCard.mpr ⟨subset_univ _,card_pair h⟩⟩

def eval (v : Fin s → X → ℝ) : Slot s → X → ℝ
  | none => 1
  | some S => ∏ i ∈ S.val, v i

theorem eval_slot {v : Fin s → X → ℝ} (hv : ∀ i, v i * v i = 1) (i j : Fin s) :
    eval v (slot i j) = v i * v j := by
  by_cases h : i = j
  · rw [slot,dite_eq_left h,eval,h,hv]
  rw [slot,dite_eq_right h,eval]
  exact prod_pair h

def hit (i j : Fin s) : Slot s → ℝ
  | none => 0
  | some S => if i = j then 0 else if i ∈ S.val ∧ j ∈ S.val then 1 else 0

private theorem hit_slot {i j : Fin s} (h : i ≠ j) (k l : Fin s) :
    hit i j (slot k l) =
      (if k = i then if l = j then 1 else 0 else 0) +
      (if k = j then if l = i then 1 else 0 else 0) := by
  by_cases hkl : k = l
  · subst l
    rw [slot,dite_eq_left rfl,hit]
    split_ifs <;> norm_num
    grind
  rw [slot,dite_eq_right hkl,hit,ite_eq_right h]
  simp only [mem_insert,mem_singleton]
  split_ifs <;> norm_num
  all_goals grind

def relation (b : Fin s → ℝ) : Slot s → ℝ :=
  (∑ i, ∑ j, (b i * b j) • Pi.single (slot i j) (1:ℝ)) - Pi.single none 1

private theorem extract_relation {i j : Fin s} (h : i ≠ j) (b : Fin s → ℝ) :
    relation b ⬝ᵥ hit i j = 2 * (b i * b j) := by
  simp only [relation,sub_dotProduct,sum_dotProduct,smul_dotProduct,smul_eq_mul,
    single_dotProduct,hit_slot h,show hit i j none = 0 from rfl,sub_zero,
    mul_add,sum_add_distrib,mul_ite,mul_zero,mul_one,← ite_sum_zero,
    sum_ite_eq',mem_univ,ite_true]
  ring

def slice (i : Fin s) : (Slot s → ℝ) →ₗ[ℝ] (Fin s → ℝ) where
  toFun a j := (a ⬝ᵥ hit i j) / 2
  map_add' a b := by ext j; rw [Pi.add_apply,add_dotProduct,add_div]
  map_smul' c a := by
    ext j
    rw [Pi.smul_apply,smul_dotProduct,smul_eq_mul,smul_eq_mul,mul_div_assoc]
    rfl

theorem slice_relation (i : Fin s) (b : Fin s → ℝ) :
    slice i (relation b) = b i • (b - Pi.single i (b i)) := by
  ext j
  change (relation b ⬝ᵥ hit i j) / 2 = _
  by_cases h : i = j
  · subst j
    have hi : hit i i = 0 := by
      funext k
      cases k <;> simp [hit]
    simp [hi]
  rw [extract_relation h,Pi.smul_apply,Pi.sub_apply,Pi.single_eq_of_ne (Ne.symm h),
    smul_eq_mul,sub_zero]
  ring

end LogRank.Layers.Split
