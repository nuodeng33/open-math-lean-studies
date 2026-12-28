module

public import Specialization.Reduce

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Submodule

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
  {M N : Submodule R K} {z u v : K} {k m : ℕ}

/-- Membership in the homogeneous localization, written with a common
denominator. We use degree zero for scalars and degree one for relations. -/
def cleared (M N : Submodule R K) (k : ℕ) (z u : K) :=
  ∃ n : ℕ, u*z^(n+k) ∈ N*M^n

lemma cleared.start (h : u*z^k ∈ N) : cleared M N k z u := by
  exact ⟨0,by rw [Nat.zero_add,pow_zero,mul_one];exact h⟩

lemma raise_to (hz : z ∈ M) (h : u*z^(m+k) ∈ N*M^m) (n : ℕ) :
    u*z^(m+n+k) ∈ N*M^(m+n) := by
  rw [show m+n+k=m+k+n by omega,pow_add,pow_add,←mul_assoc,←mul_assoc]
  exact mul_mem_mul h (M.pow_mem_pow hz n)

lemma cleared.add (hz : z ∈ M) (hu : cleared M N k z u) (hv : cleared M N k z v) :
    cleared M N k z (u+v) := by
  obtain ⟨m,hm⟩ := hu
  obtain ⟨n,hn⟩ := hv
  refine ⟨m+n,?_⟩
  rw [add_mul]
  exact Submodule.add_mem _ (raise_to hz hm n)
    (by rw [Nat.add_comm m n];exact raise_to hz hn m)

lemma cleared.mul (hu : cleared M 1 0 z u) (hv : cleared M N k z v) :
    cleared M N k z (u*v) := by
  obtain ⟨m,hm⟩ := hu
  obtain ⟨n,hn⟩ := hv
  rw [one_mul,Nat.add_zero] at hm
  refine ⟨n+m,?_⟩
  rw [show u*v*z^(n+m+k)=(v*z^(n+k))*(u*z^m) by
    rw [show n+m+k=n+k+m by omega,pow_add];ring,pow_add,←mul_assoc]
  exact mul_mem_mul hn hm

lemma cleared.zero (M N : Submodule R K) (k : ℕ) (z : K) : cleared M N k z 0 :=
  cleared.start (by rw [zero_mul]; exact Submodule.zero_mem _)

lemma cleared.neg (hu : cleared M N k z u) : cleared M N k z (-u) := by
  obtain ⟨m,hm⟩ := hu
  exact ⟨m,by rw [neg_mul];exact Submodule.neg_mem _ hm⟩

def chart (M : Submodule R K) (z : K) (hz : z ∈ M) : Subring K where
  carrier := {u | cleared M 1 0 z u}
  mul_mem' := fun ha hb => cleared.mul ha hb
  add_mem' := fun ha hb => cleared.add hz ha hb
  one_mem' := cleared.start (by rw [pow_zero,mul_one];exact Submodule.one_le.mp le_rfl)
  neg_mem' := fun ha => cleared.neg ha
  zero_mem' := cleared.zero ..

def relations (M N : Submodule R K) (z : K) (hz : z ∈ M) : Ideal (chart M z hz) where
  carrier := {u | cleared M N 1 z u.val}
  zero_mem' := cleared.zero ..
  add_mem' := fun ha hb => cleared.add hz ha hb
  smul_mem' := fun a _ h => cleared.mul a.property h

end
end MultiplicationBudget.Specialization
