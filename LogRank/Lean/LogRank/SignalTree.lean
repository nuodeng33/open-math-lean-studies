module

public import LogRank.SignalProtocol

/-! Starting from a deterministic protocol, its acceptance test for
each bit is a sum of at most 2^depth monochromatic leaf indicators. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open LogRankConjecture LogRank.Positive Finset
variable {X Y : Type} {f : X → Y → Bool} {b : Bool} {t : ℕ}

def yes (f : X → Y → Bool) (b : Bool) (x : X) (y : Y) :=
  if f x y=b then (1:ℝ) else 0

theorem gate (z : Bool → X → Y → ℝ) (g : X → Y → Bool)
    (h : ∀ i : Bool, Cost (yes g i) 1)
    (hc : ∀ i, Cost (z i) ((2:ℝ)^t)) :
    Cost (fun x y => z (g x y) x y) ((2:ℝ)^(1+t)) := by
  have he : (fun x y => z (g x y) x y) =
      yes g false*z false + yes g true*z true := by
    funext x y
    cases hx : g x y <;> simp [yes,hx]
  rw [he,pow_add,pow_one,two_mul]
  have ha i := (h i).product (hc i) (by positivity)
  simp only [one_mul] at ha
  exact (ha false).add (ha true)

theorem leaf_cost (P : Protocol X Y) (b : Bool) :
    Cost (yes P.eval b) ((2:ℝ)^P.depth) := by
  induction P with
  | leaf v =>
    rw [Protocol.depth,pow_zero]
    have hh : yes (Protocol.leaf v : Protocol X Y).eval b =
        pair (fun _ => if v=b then (1:ℝ) else 0) (fun _ => 1) := by
      funext x y
      cases v <;> cases b <;> simp [yes,pair,Protocol.eval]
    rw [hh]
    exact Cost.separable _ _ (fun _ => by split <;> norm_num) (fun _ => zero_le_one)
      (fun _ _ => by split <;> norm_num) zero_le_one
  | sendLeft f next ih =>
    have h i : Cost (yes (fun x (_ : Y) => f x) i) 1 := by
      have he : yes (fun x (_ : Y) => f x) i =
          pair (fun x => if f x=i then (1:ℝ) else 0) (fun _ => 1) := by
        funext x y
        simp [yes,pair]
      rw [he]
      exact Cost.separable _ _ (fun _ => by split <;> norm_num) (fun _ => zero_le_one)
        (fun _ _ => by split <;> norm_num) zero_le_one
    rw [Protocol.depth]
    exact gate (fun i => yes (next i).eval b) _ h (fun i =>
      (ih i).mono (pow_le_pow_right₀ (by norm_num) (by cases i <;> simp)))
  | sendRight f next ih =>
    have h i : Cost (yes (fun (_ : X) y => f y) i) 1 := by
      have he : yes (fun (_ : X) y => f y) i =
          pair (fun _ => 1) (fun y => if f y=i then (1:ℝ) else 0) := by
        funext x y
        simp [yes,pair]
      rw [he]
      exact Cost.separable _ _ (fun _ => zero_le_one) (fun _ => by split <;> norm_num)
        (fun _ _ => by split <;> norm_num) zero_le_one
    rw [Protocol.depth]
    exact gate (fun i => yes (next i).eval b) _ h (fun i =>
      (ih i).mono (pow_le_pow_right₀ (by norm_num) (by cases i <;> simp)))

end LogRank.Signal
