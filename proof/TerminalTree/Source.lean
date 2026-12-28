module

public import TerminalTests.Main

@[expose] public section
namespace MultiplicationBudget.TerminalTree
open Packing Pools Specialization Finset
noncomputable section

open scoped BigOperators
variable {A : Type} [Fintype A] [Nonempty A] {x : A → ℕ} {m f : ℕ} {p : ℝ}

def light (x : A → ℕ) (f : ℕ) := ∀ L : Finset ℕ, L.card ≤ f →
  (𝔼 i, bit (x i ∈ L)) ≤ 1/8

structure Start (x : A → ℕ) (f m : ℕ) : Prop where
  concentration : light x f
  pairs : ∀ M : Finset ℕ, M.card ≤ m →
    (𝔼 q, bit (newSum x q ∈ M)) ≤ 1/4

omit [Nonempty A] in
lemma from_atoms (concentration : light x f) (cap : ∀ v, atom (doubled x) v ≤ p)
    (pos : 0 ≤ p) (size : m*p ≤ 1/4) : Start x f m := by
  refine ⟨concentration,fun M few => ?_⟩
  apply le_trans _ size
  have le := hits cap pos M few
  have eq (q : Bool → A) : bit (newSum x q ∈ M) =
      if doubled x q ∈ M then (1:ℝ) else 0 := by
    by_cases mem : doubled x q ∈ M
    · rw [ite_eq_left mem,bit_yes (show newSum x q ∈ M from mem)]
    rw [ite_eq_right mem,bit_no (show newSum x q ∉ M from mem)]
  simp_rw [eq]
  exact le

lemma split (L : Finset ℕ) (few : L.card ≤ f) (first : light x f)
    (R : A → Finset ℕ) (right : ∀ i, (R i).card ≤ f) :
    (𝔼 q : Bool → A, (bit (x (q false) ∈ L) + bit (x (q true) ∈ R (q false)))) ≤ 1/4 := by
  rw [avg_pair]
  change (𝔼 i, 𝔼 j, (bit (x i ∈ L)+bit (x j ∈ R i))) ≤ _
  simp_rw [Finset.expect_add_distrib,Fintype.expect_const]
  linarith only [first L few,avg_le (fun i => first _ (right i))]

end
end MultiplicationBudget.TerminalTree
