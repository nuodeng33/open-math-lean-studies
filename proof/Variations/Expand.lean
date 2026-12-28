module

public import Variations.Isolation

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule

variable {K : Type} [Field K] {W X V U : Space K} {n t b i M k N r : ℕ}

lemma codim_intersection (finite : FiniteDimensional K V)
    (x : X ≤ V) (w : W ≤ V) (cost : finrank K V ≤ finrank K W + b) :
    finrank K X ≤ finrank K ↥(X ⊓ W) + b := by
  have := Submodule.finiteDimensional_of_le x
  have := Submodule.finiteDimensional_of_le w
  have eq := finrank_sup_add_finrank_inf_eq X W
  have le := Submodule.finrank_mono (sup_le x w)
  omega

lemma Long.drop (h : Long r W (n+1)) : Long r W n := by
  obtain ⟨f,hf,free⟩ := h
  refine ⟨fun i => f i.succ,fun i => hf i.succ,?_⟩
  intro u hu eq i
  let v : Fin (n+1) → K[X] := Fin.cons 0 u
  have good (j) : (v j).natDegree ≤ r := by
    induction j using Fin.cases with
    | zero => simp [v]
    | succ j => simpa [v] using hu j
  have hz : ∑ j, f j * v j = 0 := by
    rw [Fin.sum_univ_succ]
    simpa [v] using eq
  simpa [v] using free v good hz i.succ

lemma Long.shorten (h : Long r W t) (le : n ≤ t) : Long r W n := by
  induction t, le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih h.drop

def grow (t : ℕ) := t + max 1 (t/2)

variable [CharZero K] {P : Route K} {A B : Finset ℕ} {x : ℕ → K[X]}
  {Γ : ℕ → Finset K}

namespace Route

lemma Valid.intersection (h : P.Valid b n) (hi : i < n) (sub : X ≤ P.V i)
    {S : Directions K} (loss : P.loss S i ≤ 4*N) :
    finrank K X ≤ finrank K ↥(X ⊓ P.second S i) + 4*N := by
  apply codim_intersection (history_bound (h.history hi.le)).finite sub (h.second_le hi S)
  have first := (h.bound_first hi S).le
  have eq := h.loss_eq hi S
  rw [history_dim (h.history hi.le)]
  omega

theorem Selected.expansion (s : P.Selected X W n k N M r A x Γ)
    (h : P.Valid b n) (pn : 0 < N) (robust : Robust r N X t) (lim : Limited r N (P.V k))
    (hw : W ≤ P.V k) (old : Long r (W ⊓ X) t) : Long r W (grow t) := by
  obtain ⟨B,sel⟩ := anchors r (M+r) x A
  have gained := lift_to old s.start (fun i hi => (s.rows i hi).lift) sel
  have positive := s.positive h pn sel
  obtain ⟨i,hit,no,S,loss,fix,curr⟩ := s.afford h pn sel (s.upper hw lim sel)
  obtain ⟨q,nq,hq,eq⟩ := sel.rejection i hit no
  have hi := (s.good i hit).1
  have low := robust (X ⊓ P.second S i) inf_le_left (h.intersection hi (s.old i hit) loss)
  have fn : P.f i ≠ 0 := by
    have high := s.height i hit
    intro hz
    rw [a,hz,natDegree_zero] at high
    omega
  have big : M+2*r < (q*P.f i).natDegree := by
    rw [natDegree_mul nq fn]
    exact (s.height i hit).trans_le (Nat.le_add_left ..)
  have hg := rank_comparison (collect_bound x (Insert.insert i B)) low big
    (fun p hp => s.derivative sel.sub fix hit curr hq eq hp.2)
  rw [Finset.card_insert_of_notMem no] at hg
  have size : t < 2*(B.card+1) := by
    by_contra! le
    nlinarith only [hg,Nat.mul_le_mul_right (r+1) le, Nat.zero_le B.card]
  apply gained.shorten
  unfold grow
  omega

end Route

end
end MultiplicationBudget.Variations
