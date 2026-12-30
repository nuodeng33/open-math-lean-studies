module

public import LogRank.DyadAverage

/-! Translation of the coefficient cancels the two unconditional
entropies in the quotient comparison and in the averaged diagonal bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dyad

open Finset Real Spread
open scoped Classical

variable {A B C D G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype G] [Fintype I]

variable [AddCommGroup I] [AddCommGroup G]

def LinearFamily (F : I → A → G) := ∀ i j a, F (i+j) a = F i a+F j a

def distance (p : Law A) (F : I → A → G) :=
  E (coins I) fun i => R (law p (F i)) (law p (F i))

def trim (F : I → A → G) (U : AddSubgroup G) :=
  fun i a => project U (F i a)

variable {F : I → A → G}

omit [Fintype A] [Fintype I] [Fintype G] in
theorem LinearFamily.trimmed (hf : LinearFamily F) (U : AddSubgroup G) :
    LinearFamily (trim F U) := by
  intro i j a
  rw [trim,hf,map_add]
  rfl

theorem trimmed_mean (hf : LinearFamily F) (p : Law A) (U : AddSubgroup G) (i : I) :
    average p (trim F U) ≤
      info p (fun a => project U (F i a)) + (average p F - after p F (F i)) +
      (average p F - info p (F i)) := by
  have h := E_le (p := coins I) fun j _ => project_bound p (F i) (F j) U
  have hs : E (coins I) (fun j => info p (fun a => F i a + F j a)) = average p F := by
    have he (j : I) : F (i+j) = fun a => F i a+F j a := funext (hf _ _)
    simpa only [he,average] using shift (fun j => info p (F j)) i
  rw [E_add,E_add,E_const,E_add,E_add,hs,E_const] at h
  unfold average at h
  unfold average after trim
  linarith only [h]

theorem conditional_distance (ht : Binary G) (hf : LinearFamily F) (p : Law A) (i : I) :
    E (law p (F i)) (fun a => distance (fiber p (F i) a) F) ≤
      16 * average p F - 4 * info p (F i) - 12 * after p F (F i) := by
  simp only [distance]
  rw [E_swap]
  have h := E_le (p := coins I) fun j _ => shifted_bound ht p (F j) (F i)
  have hs : E (coins I) (fun j => info p (fun a => F j a + F i a)) = average p F := by
    have he (j : I) : F (i+j) = fun a => F j a+F i a := by
      rw [add_comm]
      exact funext (hf _ _)
    simpa only [he,average] using shift (fun j => info p (F j)) i
  apply h.trans
  rw [E_sub,E_sub,E_mul,E_add,hs,E_const,E_mul]
  unfold average after
  exact le_of_eq (by ring)

theorem distance_bound (ht : Binary G) (hf : LinearFamily F) (p : Law A) :
    E (coins I) (fun i => E (law p (F i)) (fun a => distance (fiber p (F i) a) F)) ≤
      12 * (average p F - first p F) := by
  apply (E_le fun i _ => conditional_distance ht hf p i).trans
  rw [E_sub,E_sub,E_const,E_mul,E_mul]
  unfold average first
  exact le_of_eq (by ring)

end LogRank.Dyad
