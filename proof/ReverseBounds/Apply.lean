module

public import ReverseBounds.Packets
public import MatrixCertificates.MultiplicationLower

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

variable {ι K : Type} [Field K] {φ : (ι → ℝ) →+* K}
  {V : ι → Space ℝ} {W : Space K} {p : ι → ℝ[X]} {m n r : ℕ}

lemma finish_iff {V : Space K} {p : K[X]} : Capped r V 0 p ↔ p ∈ V := by
  exact ⟨fun h => by cases h with | finish hn => exact hn, .finish⟩

lemma first_step {V : Space K} {p : K[X]} (h : Capped r V (m+1) p) :
    ∃ f ∈ V, ∃ g ∈ V, (f*g).natDegree ≤ r ∧ Capped r (adjoin V (f*g)) m p := by
  cases h with | gate hf hg hc h => exact ⟨_,hf,_,hg,hc,h⟩

theorem pad {V : Space K} {p : K[X]} (h : Capped r V n p) (hn : n ≤ m) :
    Capped r V m p := by
  induction hn with
  | refl => exact h
  | step _ ih =>
    refine .gate V.zero_mem V.zero_mem (by simp) ?_
    simpa [adjoin] using ih

theorem Realizes.specialize (h : Realizes φ V W) (run : ∀ i, Capped r (V i) m (p i)) :
    ∃ P, Capped r W m P ∧ Tracks φ p P := by
  induction m generalizing V W with
  | zero =>
    obtain ⟨P,hP,hx⟩ := h p fun i => finish_iff.mp (run i)
    exact ⟨P,.finish hP,hx⟩
  | succ m ih =>
    choose f hf g hg hc ht using fun i => first_step (run i)
    obtain ⟨F,hF,af⟩ := h f hf
    obtain ⟨G,hG,ag⟩ := h g hg
    have H := af.mul ag
    obtain ⟨P,hP,hx⟩ := ih (h.adjoin H) ht
    exact ⟨P,.gate hF hG (H.degree hc) hP,hx⟩

lemma automatic {K : Type} [Field K] {V : Space K} {p : K[X]} (h : Computes V n p)
    (b : ℕ) (hb : ∀ v ∈ V, v.natDegree ≤ b) (hle : 2^n*b ≤ r) : Capped r V n p := by
  induction h generalizing b with
  | finish hp => exact .finish hp
  | @gate V k p f g hf hg _ ih =>
    rw [pow_succ,mul_assoc] at hle
    have h₂ : 2*b ≤ 2^k*(2*b) := Nat.le_mul_of_pos_left _ (by positivity)
    have hd : (f*g).natDegree ≤ 2*b := by
      rw [two_mul]
      exact natDegree_mul_le.trans (Nat.add_le_add (hb f hf) (hb g hg))
    refine .gate hf hg (hd.trans (h₂.trans hle)) (ih (2*b) ?_ hle)
    intro v hv
    obtain ⟨q,hq,c,rfl⟩ := split_mem hv
    exact (natDegree_add_le ..).trans (max_le ((hb _ hq).trans (by omega))
      ((natDegree_smul_le _ _).trans hd))

theorem cap_by_budget {K : Type} [Field K] {p : K[X]} (h : Computes (inputs K) n p)
    (hn : n ≤ m) : Capped (2^m) (inputs K) m p := by
  have he : 2^n*1 ≤ (2:ℕ)^m := by
    rw [mul_one]
    exact Nat.pow_le_pow_right (by decide) hn
  exact pad (automatic h 1 inputs_degree_le_one he) hn

end
end MultiplicationBudget.ReverseBounds
