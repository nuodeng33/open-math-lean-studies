module

public import LogRank.JointAddressForce

/-! A monochromatic rectangle freezes all address bits on its full
Cartesian power. Neither side restricts any of the payload letters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture StructureCompetition
open PairBlock SlotMenu SlotMove RelayCost JointSelect
open scoped Classical

variable {X Y : Type} {s d k n b : ℕ} {t : ℝ} {f : X → Y → Bool}

def forgetBase (U : Finset X) (s d : ℕ) : Input ↥U s d ↪ Input X s d where
  toFun w := (fun i => (w.1 i).val,w.2)
  inj' := by
    intro w v h
    apply Prod.ext
    · exact funext fun i => Subtype.ext (congrFun (congrArg Prod.fst h) i)
    exact congrArg (fun u : Input X s d => u.2) h

def fullPower (U : Finset X) (s d : ℕ) : Finset (Input X s d) :=
  univ.map (forgetBase U s d)

theorem fullPower_mem {U : Finset X} (w : ↥(fullPower U s d)) (i : Fin s) :
    w.val.1 i ∈ U := by
  obtain ⟨u,_,hu⟩ := mem_map.mp w.property
  rw [← hu]
  exact (u.1 i).property

theorem fullPower_size [Fintype X] {U : Finset X}
    (hU : Fintype.card X ≤ 2^b * U.card) (s d : ℕ) :
    Fintype.card (Input X s d) ≤ 2^(s*b) * (fullPower U s d).card := by
  rw [fullPower,card_map,card_univ]
  simp only [Input,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  rw [← Nat.mul_assoc,Nat.mul_comm s b,pow_mul,← mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hU s)

theorem fixed_address [Fintype X] [Fintype Y] (hf : ¬ Mixed f b) (s d : ℕ) :
    ∃ (R : Finset (Input X s d)) (S : Finset (Input Y s d)) (v : Fin s → Bool),
      Fintype.card (Input X s d) ≤ 2^(s*b) * R.card ∧
      Fintype.card (Input Y s d) ≤ 2^(s*b) * S.card ∧
      ∀ (i : ↥R) (j : ↥S), RelayGrid.addr f i.val.1 j.val.1 = v := by
  unfold Mixed at hf
  push Not at hf
  obtain ⟨U,V,hU,hV,a,h⟩ := hf
  refine ⟨fullPower U s d,fullPower V s d,fun _ => !a,
    fullPower_size hU s d,fullPower_size hV s d,?_⟩
  intro i j
  funext l
  have hh := h _ (fullPower_mem i l) _ (fullPower_mem j l)
  change f (i.val.1 l) (j.val.1 l) = !a
  cases a <;> cases he : f (i.val.1 l) (j.val.1 l) <;> simp_all

end LogRank.JointAddress
