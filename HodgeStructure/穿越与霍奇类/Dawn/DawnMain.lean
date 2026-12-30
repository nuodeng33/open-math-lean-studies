import DawnNine
import TwinMain

namespace LocalArity
open Finset Polynomial
noncomputable section
variable {n : ℕ}

def beacon (n : ℕ) (b : Bool) : trio → ZMod (3^n) → ℤ :=
  fun _ => cluster (spots b) (3^n)

theorem ninth_split (hn : 4 ≤ n) (b : Bool) :
    let m := beacon n b
    (∀ i, shortWord (m i) ∧ occupied (m i) = 9) ∧
      (∀ e, trioWords m ∈ trioSpace (3^n) e ∧
         (trioWords m ∈ localRows (trioSpace (3^n) e) 2 ↔ b = e)) := by
  intro m
  obtain ⟨ho,ha,hc⟩ := cluster_data (spots_ok hn b)
  rw [(spots_data b).1] at ho ha
  rw [(spots_data b).2] at hc
  have hs : ∀ i, shortWord (m i) := fun _ => cluster_short _ _
  refine ⟨fun i => ⟨hs i,ho⟩,fun e => ⟨?_,?_⟩⟩
  · exact (legal_trio ((by decide : Odd 3).pow) e m hs).mpr fun _ => rfl
  rw [trio_full hn e m hs]
  have ht : ∀ i, m i = m none := fun _ => rfl
  rw [and_iff_right ht]
  change twoJets (threshold e) (total (cluster (spots b) (3^n)))
    (torque (cluster (spots b) (3^n))) ↔ b = e
  rw [ha,hc]
  cases b <;> cases e <;> simp only [twoJets,threshold,Bool.false_eq_true,ite_false,ite_true]
  · exact iff_of_true ⟨1,4,rfl,rfl⟩ trivial
  · constructor
    · rintro ⟨i,j,he,hf⟩
      omega
    · simp
  · constructor
    · rintro ⟨i,j,he,hf⟩
      omega
    · simp
  · exact iff_of_true ⟨1,4,rfl,rfl⟩ trivial

theorem dawn (hn : 4 ≤ n) :
    linked 3 1 1 1 n 2 2 ∧
    (∀ a : trio → ZMod (3^n) → ℤ, (∀ i, shortWord (a i)) → occupied (a none) < 9 →
      (trioWords a ∈ localRows (trioSpace (3^n) false) 2 ↔
       trioWords a ∈ localRows (trioSpace (3^n) true) 2)) ∧
    (∀ b, ∃ a : trio → ZMod (3^n) → ℤ, (∀ i, shortWord (a i) ∧ occupied (a i) = 9) ∧
      (∀ e, trioWords a ∈ trioSpace (3^n) e ∧
       (trioWords a ∈ localRows (trioSpace (3^n) e) 2 ↔ b = e))) :=
  ⟨comparison Nat.prime_three (by decide) (by decide) (by decide) hn (by decide) _ _,
    no_early hn,fun b => ⟨beacon n b,ninth_split hn b⟩⟩

end
end LocalArity
