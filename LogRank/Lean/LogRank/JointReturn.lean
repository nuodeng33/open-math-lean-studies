module

public import LogRank.JointReturnZero

/-! A loss of s*b suffices in the amplified table if the base table
has a monochromatic rectangle at loss b on each side. The same two
subsets witness both the vanishing menu error and the cheap patch. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture StructureCompetition
open PairBlock SlotMenu SlotMove RelayCost JointSelect
open scoped Classical

variable {X Y : Type} {s d k n b : ℕ} {t : ℝ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y]

theorem return_all (hn : 8 ≤ n) (hf : ¬ Mixed f b) :
    ∃ (R : Finset (Side X n)) (S : Finset (Side Y n)),
      Fintype.card (Side X n) ≤ 2^(66*n*b)*R.card ∧
      Fintype.card (Side Y n) ≤ 2^(66*n*b)*S.card ∧
      let L := fun a : Policy ↥R ↥S (2^(2*n)) => attainable ((2:ℝ)^(2*n)) a
      let U := targets f (index (66*n)) R S
      (∀ j : ℕ, 1 ≤ j → W L U j = 0) ∧ W_inf L U = 0 ∧ Gamma L U = 0 ∧
        ProductRate.Cheap (block (amplify f n) R S) (2^(4*n)) ∧
        ∃ a : Policy ↥R ↥S (2^(2*n)),
          (fun i j => Paths.signed (block (amplify f n) R S) i j) ∈ attainable ((2:ℝ)^(2*n)) a ∧
          targets f (index (66*n)) R S ⊆ attainable ((2:ℝ)^(2*n)) a := by
  obtain ⟨R,S,v,hR,hS,h⟩ := fixed_address hf (66*n) (132*n)
  have hd : 132*n ≤ 2^(2*n) := by have := room hn; omega
  have ht : 1 ≤ (2:ℝ)^(2*n) := one_le_pow₀ (by norm_num)
  obtain ⟨a,ha,hc⟩ := fixed_policy h (index (66*n)) hd ht
  obtain ⟨hj,hw,hg⟩ := single_zero targets_compact hc (zero_le_one.trans ht)
  have hk : (2:ℕ)^(2*n) ≤ 2^(4*n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : (2:ℝ)^(2*n) ≤ ((2^(4*n):ℕ):ℝ) := by exact_mod_cast hk
  exact ⟨R,S,hR,hS,hj,hw,hg,policy_cheap ha hk hp,a,ha,hc⟩

theorem return_menu (hn : 8 ≤ n) (hf : ¬ Mixed f b) :
    ∃ (R : Finset (Side X n)) (S : Finset (Side Y n)),
      Fintype.card (Side X n) ≤ 2^(66*n*b)*R.card ∧
      Fintype.card (Side Y n) ≤ 2^(66*n*b)*S.card ∧
      let L := fun a : Policy ↥R ↥S (2^(2*n)) => attainable ((2:ℝ)^(2*n)) a
      let U := targets f (index (66*n)) R S
      W L U (2^(2*n)) = 0 ∧ ProductRate.Cheap (block (amplify f n) R S) (2^(4*n)) ∧
        ∃ a : Policy ↥R ↥S (2^(2*n)),
          (fun i j => Paths.signed (block (amplify f n) R S) i j) ∈ attainable ((2:ℝ)^(2*n)) a ∧
          targets f (index (66*n)) R S ⊆ attainable ((2:ℝ)^(2*n)) a := by
  obtain ⟨R,S,hR,hS,hj,_,_,hp⟩ := return_all hn hf
  exact ⟨R,S,hR,hS,hj _ (Nat.one_le_pow _ _ (by decide)),hp⟩

theorem release (hn : 8 ≤ n) (hf : ¬ Mixed f b) :
    ¬ Gap f n (66*n*b) ∧ ¬ Resists (amplify f n) (2^(4*n)) (66*n*b) ∧
      ProductRate.Patch (amplify f n) (2^(4*n)) (66*n*b) := by
  obtain ⟨R,S,hR,hS,hw,hp,_⟩ := return_menu hn hf
  have h : ProductRate.Patch (amplify f n) (2^(4*n)) (66*n*b) := ⟨R,S,hR,hS,hp⟩
  refine ⟨?_,fun h' => h'.no_patch h,h⟩
  intro hg
  have ht := (hg R S hR hS).2.2.2
  rw [hw] at ht
  norm_num at ht

end LogRank.JointAddress
