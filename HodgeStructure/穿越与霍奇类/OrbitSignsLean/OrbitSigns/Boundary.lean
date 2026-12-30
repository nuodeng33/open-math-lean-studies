import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Abel

namespace OrbitSigns

open Finset

abbrev Bit := ZMod 2

theorem split_bit (v : Bit) : v = 0 ∨ v = 1 := by
  exact (show ∀ z : ZMod 2, z = 0 ∨ z = 1 from by decide) v

variable {N I : Type*} [AddGroup N] (φ : I → N →+ Bit)

def Test (t : I → Bit) : Prop :=
  ∃ n : N, ∃ b : Bit, ∀ i : I, φ i n + b = t i

def signs : Submodule Bit (I → Bit) where
  carrier := {t | Test φ t}
  zero_mem' := by
    exact ⟨0, 0, fun i => by simp⟩
  add_mem' := by
    rintro _ _ ⟨n,b,hn⟩ ⟨m,c,hm⟩
    exact ⟨n+m, b+c, fun i => by rw [Pi.add_apply, ← hn, ← hm, map_add]; abel⟩
  smul_mem' := by
    intro k t ht
    rcases split_bit k with rfl | rfl
    · rw [zero_smul]
      exact ⟨0, 0, fun i => by simp⟩
    · simpa using ht

def Closed (S : Finset I) : Prop := ∑ _i ∈ S, (1 : Bit) = 0 ∧ ∀ n, ∑ i ∈ S, φ i n = 0

theorem test_sum {t : I → Bit} (ht : Test φ t) (S : Finset I) (hS : Closed φ S) :
    ∑ i ∈ S, t i = 0 := by
  obtain ⟨n,b,h⟩ := ht
  simp_rw [← h]
  rw [sum_add_distrib, hS.2, zero_add]
  simpa [sum_mul] using congrArg (fun x : Bit => x * b) hS.1

variable [Fintype I]

theorem dual_subset (g : Module.Dual Bit (I → Bit)) :
    ∃ S : Finset I, ∀ t : I → Bit, g t = ∑ i ∈ S, t i := by
  classical
  refine ⟨univ.filter (fun i => g (Pi.single i 1) = 1), ?_⟩
  intro t
  have ht : ∑ i, t i • (Pi.single i 1 : I → Bit) = t := by
    ext j
    rw [Finset.sum_apply, sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · simp
  calc
    g t = g (∑ i, t i • (Pi.single i 1 : I → Bit)) := congrArg g ht.symm
    _ = _ := by
      rw [map_sum, sum_filter]
      apply sum_congr rfl
      intro i _
      rw [map_smul]
      rcases split_bit (g (Pi.single i 1)) with hi | hi <;> simp [hi]

theorem test_iff (t : I → Bit) :
    Test φ t ↔ ∀ S : Finset I, Closed φ S → ∑ i ∈ S, t i = 0 := by
  refine ⟨fun h => test_sum φ h, ?_⟩
  intro ht
  change t ∈ signs φ
  by_contra bad
  obtain ⟨g, hn, hg⟩ := Submodule.exists_dual_map_eq_bot_of_notMem bad inferInstance
  obtain ⟨S, hS⟩ := dual_subset g
  have zero : ∀ y : I → Bit, Test φ y → ∑ i ∈ S, y i = 0 := by
    intro y hy
    rw [← hS, ← Submodule.mem_bot Bit, ← hg, Submodule.mem_map]
    exact ⟨y, hy, rfl⟩
  have closed : Closed φ S := by
    exact ⟨zero (fun _ => 1) ⟨0,1,fun _ => by simp⟩,
      fun n => zero (fun i => φ i n) ⟨n,0,fun _ => add_zero _⟩⟩
  exact hn ((hS t).trans (ht S closed))

end OrbitSigns
