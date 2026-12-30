module

public import LogRank.JointReturnPower

/-! Retaining the single addressed row letter realizes both the full
sign table and every target obtained by cutting it to a base pair. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture StructureCompetition
open PairBlock SlotMenu SlotMove RelayCost JointSelect
open scoped Classical

variable {X Y : Type} {s d k n b : ℕ} {t : ℝ} {f : X → Y → Bool}

theorem fixed_policy {R : Finset (Input X s d)} {S : Finset (Input Y s d)}
    {v : Fin s → Bool} (h : ∀ (i : ↥R) (j : ↥S), RelayGrid.addr f i.val.1 j.val.1 = v)
    (z : (Fin s → Bool) ≃ Fin (2^s)) (hd : d ≤ k) (ht : 1 ≤ t) :
    ∃ a : Policy ↥R ↥S k,
      (fun i j => Paths.signed (block (table f s d z) R S) i j) ∈ attainable t a ∧
      targets f z R S ⊆ attainable t a := by
  have hh : Fintype.card (Paths.Bits d)^1 ≤ 2^k := by
    rw [pow_one,show Fintype.card (Paths.Bits d) = 2^d by simp [Paths.Bits,Paths.Word]]
    exact Nat.pow_le_pow_right (by decide) hd
  obtain ⟨_,_,_,hc⟩ := SlotMenu.cover (m := 2^s) (j := 2^s) entry entry_sq
    (by positivity) (by simp) hh ht
  obtain ⟨a,_,ha⟩ := hc (z v) (z v)
  let e (i : ↥R) := i.val.2
  let g (j : ↥S) := j.val.2
  let u := onInputs e g a
  have eq : (fun i j => Paths.signed (block (table f s d z) R S) i j) =
      (fun i j => entry (e i (z v)) (g j (z v))) := by
    funext i j
    change entry (e i (z (RelayGrid.addr f i.val.1 j.val.1)))
      (g j (z (RelayGrid.addr f i.val.1 j.val.1))) = _
    rw [h i j]
  have hl : Lift (fun i j => Paths.signed (block (table f s d z) R S) i j) u.P u.Q t := by
    rw [eq]
    exact onInputs_mem e g ha
  refine ⟨u,hl,?_⟩
  rintro _ ⟨⟨x,y⟩,rfl⟩
  exact cutLift (fun i : ↥R => i.val.1 = x) (fun j : ↥S => j.val.1 = y)
    (zero_le_one.trans ht) hl

theorem policy_cheap {u : Policy X Y k} {m : ℕ}
    (h : (fun i j => Paths.signed f i j) ∈ attainable t u)
    (hk : k ≤ m) (ht : t ≤ m) : ProductRate.Cheap f m := by
  have hpow : (2:ℕ)^k ≤ 2^m := Nat.pow_le_pow_right (by decide) hk
  obtain ⟨Z,_,A,B,hA,hB,hF⟩ := h
  exact ⟨u.I,u.J,inferInstance,inferInstance,u.P,u.Q,u.unitP,u.unitQ,
    u.boundP.trans hpow,u.boundQ.trans hpow,Z,inferInstance,A,B,
    fun i j => (hA i j).trans ht,fun j i => (hB j i).trans ht,hF⟩

end LogRank.JointAddress
