module

public import StructureCompetition.BinaryForms.Cuts

/-! The closing comparison uses the degree parity, including the possibility of a sign change across the cut. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {x t b : ℝ} {l : List ℝ} {S : Finset ℝ} {a : ℝ → ℝ} {d n : ℕ}

theorem sineProduct_left (h : ∀ q∈l, x<q ∧ q<t) (ht : t<x+π) :
    0<(-1:ℝ)^l.length * sineProduct l x := by
  induction l with
  | nil => simp [sineProduct]
  | cons q l ih =>
    have hq := h q List.mem_cons_self
    have hh := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have he := sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hq.1)
      (by linarith only [ht,hq.2])
    rw [List.length_cons,pow_succ,sineProduct_cons]
    linarith only [mul_pos hh (neg_pos.mpr he)]

theorem sign_endpoints (hn : S.Nonempty) (hs : ∀ x∈S, x∈Ioc b (b+π)) (ha : ∀ x∈S, a x≠0) :
    0<(-1:ℝ)^(changes S a).card*a (S.min' hn)*a (S.max' hn) := by
  obtain ⟨l,hc,hi,hv⟩ := internal_cuts hn hs ha
  have hx := hs _ (S.min'_mem hn)
  have ht := hs _ (S.max'_mem hn)
  have he := sineProduct_left hi (by linarith only [hx.1,ht.2])
  have hm := hv _ (S.min'_mem hn)
  rw [←hc]
  apply pos_of_mul_pos_left _ (sq_nonneg (sineProduct l (S.min' hn)))
  linarith only [mul_pos he hm]

def variations (d : ℕ) (S : Finset ℝ) (a : ℝ → ℝ) :=
  if h : S.Nonempty then (changes S a).card +
    if (-1:ℝ)^d * a (S.min' h) * a (S.max' h) < 0 then 1 else 0 else 0

theorem variations_eq (d : ℕ) (a : ℝ → ℝ) (h : S.Nonempty) :
    variations d S a=(changes S a).card +
      if (-1:ℝ)^d * a (S.min' h) * a (S.max' h) < 0 then 1 else 0 := by
  rw [variations,dite_eq_left h]

theorem variation_parity (hn : S.Nonempty) (hs : ∀ x∈S, x∈Ioc b (b+π))
    (ha : ∀ x∈S, a x≠0) (h : variations d S a≤d) :
    Even (d-variations d S a) := by
  have he := sign_endpoints hn hs ha
  rw [variations_eq d a hn] at h ⊢
  let c := (changes S a).card
  have hh : (-1:ℝ)^d * a (S.min' hn)*a (S.max' hn) =
      (-1:ℝ)^(d-c) * ((-1:ℝ)^c * a (S.min' hn)*a (S.max' hn)) := by
    rw [←mul_assoc,←mul_assoc,←pow_add,Nat.sub_add_cancel
      (show c≤d from le_trans (Nat.le_add_right _ _) h)]
  rw [hh]
  split
  · rename_i neg
    have neg' : (-1:ℝ)^(d-c)<0 := neg_of_mul_neg_left neg he.le
    have hn' : ¬Even (d-c) := fun e => by rw [e.neg_one_pow] at neg'; norm_num at neg'
    rw [Nat.even_iff] at hn' ⊢
    unfold c at hn'
    omega
  rename_i nh
  rw [Nat.add_zero]
  rcases Nat.even_or_odd (d-c) with h₁|h₁
  · exact h₁
  rw [h₁.neg_one_pow,neg_one_mul] at nh
  exact (nh (neg_neg_of_pos he)).elim

end
end StructureCompetition.BinaryForms
