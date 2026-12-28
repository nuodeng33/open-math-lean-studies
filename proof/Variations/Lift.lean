module

public import Variations.Anchors

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule

variable {K : Type} [Field K] {A B : Finset ℕ} {x : ℕ → K[X]} {i n d M r : ℕ}
  {S T V W X : Space K} {p q : K[X]}

def Long (r : ℕ) (V : Space K) (n : ℕ) : Prop :=
  ∃ u : Fin n → K[X], (∀ i, u i ∈ V) ∧ Independent r u

lemma Long.mono (h : Long r V n) (le : V ≤ W) : Long r W n := by
  obtain ⟨u,hu,free⟩ := h
  exact ⟨u,fun i => le (hu i),free⟩

lemma zero_long (r : ℕ) (V : Space K) : Long r V 0 :=
  ⟨Fin.elim0,fun i => Fin.elim0 i,fun _ _ _ i => Fin.elim0 i⟩

lemma Room.lower (h : Room r (M+r) S p) (hq : q ∈ low K M) :
    Room r (M+r) (low K M ⊔ S) (p-q) := by
  intro u un um hit
  apply h u un um
  have sub : (low K M ⊔ S)*low K r ≤ S*low K r ⊔ low K (M+r) := by
    rw [Submodule.sup_mul]
    exact sup_le ((low_product ..).trans le_sup_right) le_sup_left
  have mem := (show (low K M ⊔ S)*low K r ⊔ low K (M+r) ≤ S*low K r ⊔ low K (M+r)
    from sup_le sub le_sup_right) hit
  have small := low_product K M r (Submodule.mul_mem_mul hq um)
  have sum := (S*low K r ⊔ low K (M+r)).add_mem mem (Submodule.mem_sup_right small)
  rwa [sub_mul,sub_add_cancel] at sum

lemma Long.insert (h : Long r V n) (le : V ≤ W) (hp : p ∈ W)
    (free : Room r d V p) : Long r W (n+1) := by
  obtain ⟨u,hu,ind⟩ := h
  refine ⟨Fin.cons p u,?_,?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact hp
    | succ i => simpa using le (hu i)
  intro f hf eq
  rw [Fin.sum_univ_succ] at eq
  simp only [Fin.cons_zero,Fin.cons_succ] at eq
  have hz : f 0 = 0 := by
    by_contra ne
    apply free _ ne (mem_low.mpr (hf 0))
    rw [eq_neg_of_add_eq_zero_left eq]
    apply Submodule.mem_sup_left
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro i _
    exact mul_mem_mul (hu i) (mem_low.mpr (hf i.succ))
  rw [hz,mul_zero,zero_add] at eq
  intro i
  induction i using Fin.cases with
  | zero => exact hz
  | succ i => exact ind (fun j => f j.succ) (fun j => hf j.succ) eq i

theorem lift_all (h : Long r (W ⊓ X) n) (hx : X ≤ low K M)
    (rows : ∀ i ∈ B, x i ∈ W ⊔ low K M)
    (sep : ∀ i ∈ B, Room r (M+r) (collect x (prior B i)) (x i)) :
    Long r (W ⊓ (low K M ⊔ collect x B)) (n+B.card) := by
  induction B using Finset.induction_on_max with
  | empty =>
    rw [collect_empty,sup_bot_eq,Finset.card_empty,Nat.add_zero]
    exact h.mono (inf_le_inf le_rfl hx)
  | @insert i A later ih =>
    have sub : A ⊆ insert i A := Finset.subset_insert ..
    have old := ih (fun j hj => rows j (sub hj)) (fun j hj =>
      (sep j (sub hj)).mono (collect_subset _ (prior_subset sub j)))
    have fresh : i ∉ A := fun hi => (lt_irrefl i) (later i hi)
    rw [Finset.card_insert_of_notMem fresh,←Nat.add_assoc]
    obtain ⟨p,hp,q,hq,eq⟩ := mem_sup.mp (rows i (Finset.mem_insert_self ..))
    have le := inf_le_inf (show W ≤ W from le_rfl)
      (sup_le_sup_left (collect_subset x sub) (low K M))
    have f := (sep i (Finset.mem_insert_self ..)).mono (collect_subset x (show A ⊆
      prior (insert i A) i from fun j hj => Finset.mem_filter.mpr ⟨sub hj,later j hj⟩))
    apply old.insert le (p := x i-q) (d := M+r)
    · refine ⟨by rw [←eq,add_sub_cancel_right];exact hp,?_⟩
      exact Submodule.sub_mem _ (mem_sup_right (at_mem _ (Finset.mem_insert_self ..))) (mem_sup_left hq)
    exact (f.lower hq).mono inf_le_right

theorem lift_to (h : Long r (W ⊓ X) n) (hx : X ≤ low K M)
    (rows : ∀ i ∈ A, x i ∈ W ⊔ low K M) (sel : Anchors r (M+r) x A B) :
    Long r W (n+B.card) :=
  (lift_all h hx (fun i hi => rows i (sel.sub hi)) sel.separate).mono inf_le_left

end
end MultiplicationBudget.Variations
