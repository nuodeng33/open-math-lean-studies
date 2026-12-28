module

public import CutRanks.Restrict
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open ReverseBounds BudgetAsymptotics.Circuit Module Submodule

variable {K : Type} [Field K] {V W : Space K} {p : K[X]} {b n k l r : ℕ}

abbrev low (K : Type) [Field K] (r : ℕ) := degreeLT K (r+1)

lemma mem_low : p ∈ low K r ↔ p.natDegree ≤ r := by
  rw [low,degreeLT_succ_eq_degreeLE,mem_degreeLE,←natDegree_le_iff_degree_le]

lemma low_dim (K : Type) [Field K] (r : ℕ) : finrank K (low K r) = r+1 := by
  rw [low,(degreeLTEquiv K (r+1)).finrank_eq,Module.finrank_pi,Fintype.card_fin]

lemma low_bound (K : Type) [Field K] (r : ℕ) : Bound (low K r) (r+1) :=
  ⟨Module.Finite.of_surjective (degreeLTEquiv K (r+1)).symm.toLinearMap
    (degreeLTEquiv K (r+1)).symm.surjective,(low_dim K r).le⟩

lemma one_column (f : K[X]) : Bound (span K {f}) 1 := by
  simpa only [Set.range_const,Fintype.card_fin] using columns (fun _ : Fin 1 => f)

lemma history_bound (h : History b n V) : Bound V (n+2) := by
  induction h with
  | start =>
    rw [inputs,span_insert]
    exact (one_column _).sup (one_column _)
  | step _ _ _ _ _ ih =>
    exact ih.sup (one_column _)

structure Cut (k l r c : ℕ) (V U E : Space K) : Prop where
  left : Bound V (k+2)
  right : Bound U (2*l+1)
  rest : FiniteDimensional K E
  cost : finrank K E+c ≤ k^2+3*k+l^2
  image : low K r ≤ V*U ⊔ E

variable [CharZero K]

lemma sweep_back (h : History b (k+n) W) (s : Sweep l W p) :
    ∃ V, History b k V ∧ Sweep (l+n) V p := by
  induction n generalizing l W with
  | zero => exact ⟨_,h,s⟩
  | succ n ih =>
    rw [Nat.add_succ] at h
    cases h with
    | step old left right _ _ =>
      rw [show l+(n+1)=l+1+n by omega]
      exact ih old (pull_gate left right s)

lemma split_history (h : History b (k+l) W) (hit : p ∈ W) :
    ∃ V, History b k V ∧ Sweep l V p := by
  obtain ⟨V,hv,eq⟩ := sweep_back h (finish hit)
  exact ⟨V,hv,by simpa using eq⟩

theorem history_cut (h : History b (k+l) W) (hit : p ∈ W) (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val)) :
    ∃ (V U E : Space K) (D : Finset ℕ) (c : ℕ), History b k V ∧ Pivots V D ∧ Ledger b D k c ∧ Cut k l r c V U E := by
  obtain ⟨V,hv,s⟩ := split_history h hit
  obtain ⟨D,c,t,led,piv,df,pay⟩ := hv.account.valid
  obtain ⟨U,E,hu,he,der⟩ := sweep_image s df piv
  have h₁ := he.le
  refine ⟨V,U,E,D,c,hv,piv,led,history_bound hv,hu,he.finite,by omega,?_⟩
  intro q hq
  obtain ⟨d,rfl⟩ := tangent_surjective hd hi (mem_low.mp hq)
  exact der d

end
end MultiplicationBudget.CutRanks
