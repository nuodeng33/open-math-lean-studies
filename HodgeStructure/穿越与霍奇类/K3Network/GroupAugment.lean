import GroupRoot
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Subgroup.Basic

/-! An adjacent signed edge and cyclic translates generate the full
integral zero-sum lattice. -/

namespace KSGroups

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

def shift (h : I ≃ I) (x : I → ℤ) : I → ℤ := fun i => x (h.symm i)

omit [Fintype I] in
theorem edge_shift (h : I ≃ I) (a b : I) :
    shift h (atom a - atom b) = atom (h a) - atom (h b) := by
  funext i
  simp only [shift, atom, Pi.sub_apply, Equiv.symm_apply_eq]

omit [Fintype I] in
theorem all_edges (h : I ≃ I) (S : AddSubgroup (I → ℤ))
    (hs : ∀ x ∈ S, shift h x ∈ S)
    (a : I) (ha : atom (h a) - atom a ∈ S) (j : ℕ) :
    atom (h^[j] a) - atom a ∈ S := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he := hs _ ih
    rw [edge_shift] at he
    have hh := S.add_mem he ha
    rw [sub_add_sub_cancel] at hh
    rw [Function.iterate_succ_apply']
    exact hh

theorem generate (h : I ≃ I) (S : AddSubgroup (I → ℤ))
    (hs : ∀ x ∈ S, shift h x ∈ S)
    (transitive : ∀ a b, ∃ j : ℕ, h^[j] a = b)
    (x : I → ℤ) (hx : x ∈ S)
    (hz : ∑ i, x i = 0) (hn : sqNorm x = 2)
    (short : sqNorm (x + shift h x) ≤ 2)
    (v : I → ℤ) (hv : ∑ i, v i = 0) : v ∈ S := by
  obtain ⟨a,ha⟩ := adjacent x (shift h x) h hz hn (by simp [shift]) short
  have edge : atom (h a) - atom a ∈ S := by
    rcases ha with h1 | h2
    · rw [h1] at hx
      simpa using S.neg_mem hx
    · rwa [h2] at hx
  have anyEdge : ∀ i, atom i - atom a ∈ S := by
    intro i
    obtain ⟨j,hj⟩ := transitive a i
    simpa [hj] using all_edges h S hs a edge j
  have eq : v = ∑ i, v i • (atom i - atom a) := by
    funext t
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.sub_apply, zsmul_eq_mul, Int.cast_id, mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hv, zero_mul, sub_zero]
    simp [atom]
  rw [eq]
  exact S.sum_mem (fun i _ => S.zsmul_mem (anyEdge i) _)

end KSGroups