module

public import Pools.Projection

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {J I A Ω T : Type}

def Allowed (top : Bool) (p : J → A) := top = true → Function.Injective p

open Classical in
def guarded (top : Bool) (p : J → A) (v : ℝ) := if Allowed top p then v else 0

lemma guarded_le {top : Bool} (p : J → A) {v : ℝ} (pos : 0 ≤ v) : guarded top p v ≤ v := by
  unfold guarded
  split <;> simp [pos]

lemma guarded_good {top : Bool} {p : J → A} (h : Allowed top p) (v : ℝ) :
    guarded top p v = v := by rw [guarded,ite_eq_left h]

lemma sub_allowed {top : Bool} {q : J → Bool → A} (h : Allowed top (Function.uncurry q))
    {e : I → J} (inj : Function.Injective e) :
    Allowed top (Function.uncurry (q ∘ e)) := by
  intro yes
  exact (h yes).comp (inj.prodMap Function.injective_id)

variable [Fintype Ω] [Fintype T] [Fintype A] [Nonempty A]

/-- Every sparse test is compared with independent uniform proposals.
For the final two layers we also keep the disjointness constraint. -/
def Layer (top : Bool) (b : ℝ) (X : Ω → A → ℕ) (Y : T → J → ℕ) :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (e : I → J), Function.Injective e →
  ∀ φ : (I → ℕ) → ℝ, (∀ v, 0 ≤ φ v) →
    (𝔼 t, φ (Y t ∘ e)) ≤ b^Fintype.card I *
      𝔼 p : I × Bool → A, guarded top p (𝔼 x, φ (together p (X x)))

variable {top : Bool} {b : ℝ} {π : T → Ω} {q : T → J → Bool → A}

theorem layer [DecidableEq J] [Fintype J] (X : Ω → A → ℕ)
    (ctl : Controlled univ π q b) (guard : ∀ t, Allowed top (Function.uncurry (q t))) :
    Layer top b X (fun t => together (Function.uncurry (q t)) (X (π t))) := by
  classical
  intro I _ _ e inj φ pos
  let F := fun x (g : I → Bool → A) =>
    guarded top (Function.uncurry g) (φ (together (Function.uncurry g) (X x)))
  have nn : ∀ x g, 0 ≤ F x g := by
    intro x g
    unfold F guarded
    split
    · exact pos _
    exact le_rfl
  have project := ctl.project inj (fun _ => mem_univ _) F nn
  have same (t : T) : F (π t) (q t ∘ e) =
      φ (together (Function.uncurry (q t)) (X (π t)) ∘ e) :=
    guarded_good (sub_allowed (guard t) inj) _
  simp_rw [same] at project
  apply project.trans_eq
  congr 1
  refine Fintype.expect_equiv (Equiv.curry I Bool A).symm _ _ ?_
  intro g
  change (𝔼 x, F x g) = guarded top (Function.uncurry g)
    (𝔼 x, φ (together (Function.uncurry g) (X x)))
  unfold F guarded
  by_cases h : Allowed top (Function.uncurry g)
  · simp only [ite_eq_left h]
  simp only [ite_eq_right h,Finset.expect_const_zero]

end
end MultiplicationBudget.Pools
