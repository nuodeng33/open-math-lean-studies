module

public import LogRank.LabelVisibility

/-! A rectangle covering one colour may contain both colours.
Each rectangle can have its own low-rank fit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


variable {q k R d : ℕ} {g : Indexed n q → Indexed n q → Bool}

def panelBudget (m k R : ℕ) := (131328*m+2) * height (2*(k+1)*(R+1)) + 2

theorem paid_slice (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    (hg : (bitMatrix g).rank ≤ R) (s t : Fin q)
    {U V : Set (Indexed n q)} (hp : Panels.Panel (noisy B g) U V k)
    (A : Finset (Square n)) (hu : ∀ x ∈ A, (x,s) ∈ U) (hv : ∀ x ∈ A, (x,t) ∈ V) :
    2^(m*m) * A.card ≤ 2^(panelBudget m k R) * Fintype.card (Square n) := by
  rw [← Fintype.card_coe]
  apply patch_size B hn hm (Subtype.val : ↥A → Square n) Subtype.val_injective
  apply patch_rank B _ s t hg
  exact hp ↥A ↥A (fun i => (i.val,s)) (fun j => (j.val,t))
    (fun i => hu _ i.property) (fun j => hv _ j.property)

theorem panel_cost (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    (hg : (bitMatrix g).rank ≤ R) (hq : R+1 < q) (b : Bool)
    (hc : Panels.Family (noisy B g) b d k) :
    2^(m*m) ≤ d * q^2 * 2^(panelBudget m k R) := by
  classical
  obtain ⟨U,V,h,hp⟩ := hc
  let A (p : Fin d × Fin q × Fin q) := univ.filter fun x : Square n =>
    (x,p.2.1) ∈ U p.1 ∧ (x,p.2.2) ∈ V p.1
  have he : univ ⊆ univ.biUnion A := by
    intro x _
    obtain ⟨s,t,hst⟩ := noisy_visible B (by omega) ((Nat.succ_le_succ hg).trans_lt hq) x b
    obtain ⟨i,hi,hj⟩ := h _ _ hst
    exact mem_biUnion.mpr ⟨(i,s,t),mem_univ _,mem_filter.mpr ⟨mem_univ _,hi,hj⟩⟩
  have hs (p : Fin d × Fin q × Fin q) :
      2^(m*m) * (A p).card ≤ 2^(panelBudget m k R) * Fintype.card (Square n) :=
    paid_slice B hn hm hg p.2.1 p.2.2 (hp p.1) _
      (fun _ hx => (mem_filter.mp hx).2.1) (fun _ hx => (mem_filter.mp hx).2.2)
  have hle : Fintype.card (Square n) ≤ ∑ p, (A p).card := by
    rw [← card_univ]
    exact (card_le_card he).trans card_biUnion_le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card (Square n) from Fintype.card_pos)
  apply (Nat.mul_le_mul_left _ hle).trans
  rw [mul_sum]
  apply (sum_le_sum fun p _ => hs p).trans
  rw [sum_const,card_univ,smul_eq_mul]
  simp only [Fintype.card_prod,Fintype.card_fin]
  exact le_of_eq (by ring)

end LogRank.BlockLift
