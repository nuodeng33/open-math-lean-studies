module

public import Packing.Ready

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {J T Ω : Type} {R : Finset J} {p : J → T}

open Classical in
def refresh (R : Finset J) (p : J → T) (x : T → Ω) (y : J → Ω) (t : T) :=
  if hit : ∃ j ∈ R, p j = t then y hit.choose else x t

lemma on_refresh (inj : Set.InjOn p (R : Set J)) (x : T → Ω) (y : J → Ω)
    {j : J} (hj : j ∈ R) : refresh R p x y (p j) = y j := by
  have found : ∃ i ∈ R, p i=p j := ⟨j,hj,rfl⟩
  rw [refresh,dite_eq_left found,inj found.choose_spec.1 hj found.choose_spec.2]

lemma off_refresh (x : T → Ω) (y : J → Ω) {t : T}
    (miss : ∀ j ∈ R, p j ≠ t) : refresh R p x y t = x t := by
  rw [refresh,dite_eq_right]
  rintro ⟨j,hj,eq⟩
  exact miss _ hj eq

variable [DecidableEq J]

def swap (R : Finset J) (p : J → T) (q : (T → Ω) × (J → Ω)) :=
  (refresh R p q.1 q.2,fun j => if j ∈ R then q.1 (p j) else q.2 j)

theorem twice (inj : Set.InjOn p (R : Set J)) :
    Function.Involutive (swap (Ω := Ω) R p) := by
  rintro ⟨x,y⟩
  refine Prod.ext (funext fun t => ?_) (funext fun j => ?_)
  · by_cases hit : ∃ i ∈ R, p i = t
    · obtain ⟨i,hi,rfl⟩ := hit
      simp only [swap,on_refresh inj _ _ hi,ite_eq_left hi]
    push Not at hit
    simp only [swap,off_refresh _ _ hit]
  by_cases yes : j ∈ R
  · simp only [swap,ite_eq_left yes,on_refresh inj _ _ yes]
  simp only [swap,ite_eq_right yes]

variable [DecidableEq T] [Fintype J] [Fintype T] [Fintype Ω] [Nonempty Ω]

/-- Refresh injectively addressed slots with independent uniform values.
The joint exchange is an involution, so every test keeps its mean. -/
theorem resample (inj : Set.InjOn p (R : Set J)) (f : (T → Ω) → ℝ) :
    (𝔼 x, f x) = 𝔼 x : T → Ω, 𝔼 y : J → Ω, f (refresh R p x y) := by
  let e := (twice (Ω := Ω) inj).toPerm
  let g := fun q : (T → Ω) × (J → Ω) => f q.1
  have eq := Fintype.expect_equiv e (fun q => g (e q)) g (fun _ => rfl)
  rw [avg_prod,avg_prod] at eq
  have same (x : T → Ω) : (𝔼 y : J → Ω, g (x,y)) = f x :=
    Fintype.expect_const (ι := J → Ω) (f x)
  simp_rw [same] at eq
  exact eq.symm

end
end MultiplicationBudget.Pools
