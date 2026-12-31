import CurveWeights

/-! Evaluate an arbitrary trio of actual correction choices on each edge. -/
namespace CurveTensor
open List
variable {I V B X : Type*} [AddCommGroup V] [AddCommGroup B] [DecidableEq I]

inductive Choice (e : Edge I V) (n : ℤ) : V → V → Prop
  | left : Choice e n e.x (n • e.z)
  | right : Choice e n e.y (n • (e.w - e.z))
  | both : Choice e n (e.x + e.y) (n • e.w)

inductive Adjusted (c : Edge I V → ℤ) (v : I → V) :
    List (Edge I V) → (I → V) → Prop
  | nil : Adjusted c v [] v
  | cons {e es x a b} : Adjusted c v es x → Choice e (c e) a b →
      Adjusted c v (e :: es) (e.addAt a b x)

theorem all_choices (c : Edge I V → ℤ) (v : I → V) (F : Forms I V B)
    (es : List (Edge I V)) (h : ∀ y, Adjusted c v es y → F y = 0) :
    steps (fun e => e.signed (c e)) es F v = 0 := by
  induction es generalizing F with
  | nil => exact h _ .nil
  | cons e es ih =>
    have hz (a b : V) (he : Choice e (c e) a b) :
        steps (fun e => e.signed (c e)) es (e.visit a b F) v = 0 :=
      ih _ fun _ hy => h _ (.cons hy he)
    simp only [steps, AddMonoidHom.comp_apply, Edge.signed, AddMonoidHom.add_apply,
        AddMonoidHom.sub_apply, map_sub, map_add, Pi.sub_apply, Pi.add_apply]
    unfold Edge.signed at hz
    rw [hz _ _ .left,hz _ _ .right,hz _ _ .both,add_zero,sub_zero]

theorem signed_decomposition (c : X → Edge I V → ℤ) (v : X → I → V)
    (all : List (Edge I V)) (j : ℕ)
    (F : MultilinearMap (RingHom.id ℤ) (fun _ : I => V) B)
    (tests : ∀ es, es <+ all → all.length ≤ es.length + j →
      ∀ x y, Adjusted (c x) (v x) es y → F y = 0) :
    (fun x => F (v x)) ∈ generated c v all j := by
  refine discard (action c) (observe v) (fun _ => (F : Forms I V B))
    (generated c v all j) all j (high_terms c v all j F) ?_
  intro es he hj
  have h : observe v (steps (action c) es (fun _ => (F : Forms I V B))) = 0 := by
    funext x
    change steps (action c) es (fun _ => (F : Forms I V B)) x (v x) = 0
    rw [steps_action]
    exact all_choices (c x) (v x) F es (tests es he hj x)
  rw [h]
  exact AddSubgroup.zero_mem _

end CurveTensor
