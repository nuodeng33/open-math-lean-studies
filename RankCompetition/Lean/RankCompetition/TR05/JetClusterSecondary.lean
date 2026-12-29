module

public import RankCompetition.TR05.JetCircuitSeparation

/-!
Place secondary blocks on disjoint intervals of the first axis.
All blocks may reuse the initial interval of the second axis.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster

open Circuit

private theorem secondary_on {T : Type} {a b L : ℕ} (n : T → ℕ)
    (hn : ∀ t, 0 < n t) (hl : L ≤ b) (hb : ∀ t, n t ≤ L) (S : Finset T)
    (hc : (∑ t ∈ S, n t) ≤ a) :
    ∃ z : T → Seed (Fin a) (Fin b), ∀ W : Space (Fin a) (Fin b),
      (∀ t ∈ S, ∀ p, p < n t → line (z t) p ∈ W) →
      (∀ t ∈ S, ∀ p q, p+1 < n t → q+1 < n t → shift (z t) p q ∈ W) →
      Stock W (∑ t ∈ S, (n t + (n t-1)^2))
        (fun x y => x.val < (∑ t ∈ S, n t) ∧ y.val < L) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,fun W _ _ => ?_⟩
    rw [sum_empty]
    exact Stock.zero _ _
  | @insert t S ht ih =>
    rw [sum_insert ht] at hc
    obtain ⟨z,hz⟩ := ih (by omega)
    let k := ∑ i ∈ S, n i
    have h₀ := hn t
    have h₁ := hb t
    have ha₀ : 0 < a := by omega
    have hb₀ : 0 < b := by omega
    let X := early ha₀ k
    let Y := early hb₀ 0
    let z' : T → Seed (Fin a) (Fin b) :=
      fun i => if i=t then sample X Y (n t) else z i
    have he : z' t = sample X Y (n t) := ite_eq_left rfl
    have hu (i : T) (hi : i ∈ S) : z' i = z i :=
      ite_eq_right (show i ≠ t from fun h => ht (h ▸ hi))
    refine ⟨z',?_⟩
    intro W hline hshift
    have h' := hz W
      (fun i hi p hp => by
        rw [← hu i hi]
        exact hline i (mem_insert_of_mem hi) p hp)
      (fun i hi p q hp hq => by
        rw [← hu i hi]
        exact hshift i (mem_insert_of_mem hi) p q hp hq)
    have hr : rich X Y (n t) W := by
      constructor
      · intro p hp
        rw [← read_line _ _ hp,← he]
        exact hline t (mem_insert_self ..) p hp
      intro p q hp hq
      rw [← read_shift _ _ hp hq,← he]
      exact hshift t (mem_insert_self ..) p q hp hq
    have hnew : Stock W (n t + (n t-1)^2)
        (fun x y => k ≤ x.val ∧ x.val < n t+k ∧ y.val < L) := by
      refine (hr.stock h₀ (early_distinct (by dsimp [k];omega)) (early_distinct (by omega))).relax ?_
      rintro _ _ ⟨⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩,_⟩
      dsimp only [X,Y,early]
      rw [Nat.mod_eq_of_lt (by dsimp [k];omega : k+i < a),Nat.mod_eq_of_lt (by omega : 0+j < b)]
      omega
    rw [sum_insert ht,sum_insert ht]
    refine (hnew.join h' (fun _ _ hx hy => (Nat.not_lt_of_le hx.1) hy.1)).relax ?_
    rintro x y (⟨_,hx,hy⟩ | ⟨hx,hy⟩)
    · exact ⟨hx,hy⟩
    exact ⟨by omega,hy⟩

theorem secondary {T : Type} [Fintype T] {a b k L : ℕ}
    (n : T → ℕ) (hn : ∀ t, 0 < n t) (hk : k ≤ a) (hl : L ≤ b)
    (hc : (∑ t, n t) ≤ k) (hb : ∀ t, n t ≤ L) :
    ∃ z : T → Seed (Fin a) (Fin b), ∀ W : Space (Fin a) (Fin b),
      (∀ t p, p < n t → line (z t) p ∈ W) →
      (∀ t p q, p+1 < n t → q+1 < n t → shift (z t) p q ∈ W) →
      Stock W (∑ t, (n t + (n t-1)^2)) (fun x y => x.val < k ∧ y.val < L) := by
  obtain ⟨z,hz⟩ := secondary_on n hn hl hb univ (hc.trans hk)
  refine ⟨z,fun W h₁ h₂ => ?_⟩
  exact (hz W (fun t _ => h₁ t) (fun t _ => h₂ t)).relax
    (fun _ _ h => ⟨h.1.trans_le hc,h.2⟩)

end RankCompetition.TR05.Jet.Cluster
