module

public import LogRank.JetUnshuffle

/-! Unshuffle through either side of an ordered triple of outputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

theorem split_swap (u : List Z) (f : List Z → List Z → ℝ) :
    splitSum u (fun a b => f b a) = splitSum u f := by
  induction u generalizing f with
  | nil => rfl
  | cons z u ih =>
    rw [splitSum,splitSum,ih (fun a b => f a (z::b)),ih (fun a b => f (z::a) b),add_comm]

theorem split_three (u : List Z) (f : List Z → List Z → List Z → ℝ) :
    splitSum u (fun m c => splitSum m (fun a b => f a b c)) =
      splitSum u (fun a m => splitSum m (fun b c => f a b c)) := by
  induction u generalizing f with
  | nil => rfl
  | cons z u ih =>
    simp only [splitSum,split_add]
    rw [ih (fun a b c => f (z::a) b c),ih (fun a b c => f a (z::b) c),
      ih (fun a b c => f a b (z::c)),add_assoc]

theorem cut_nonneg (p : Key Z d × Key Z d) (w : Key Z d) : 0 ≤ cut Z d p w := by
  apply split_nonneg
  intro a b
  unfold hits
  split <;> norm_num

theorem cut_length (u v w : Key Z d) (h : u.val.length + v.val.length ≠ w.val.length) :
    cut Z d (u,v) w = 0 := by
  have he (a b : List Z) (hl : a.length + b.length = w.val.length) :
      hits u.val v.val a b = 0 := by
    unfold hits
    exact ite_eq_right fun hh => h (by rwa [← hh.1,← hh.2])
  rw [cut_entry,split_congr w.val _ (fun _ _ => 0) he,split_const,mul_zero]

theorem cut_swap (u v w : Key Z d) : cut Z d (u,v) w = cut Z d (v,u) w := by
  rw [cut_entry,cut_entry,← split_swap _ (hits v.val u.val)]
  apply split_congr
  intro a b _
  unfold hits
  split_ifs <;> grind

theorem split_read_eval (z w : Z → ℝ) (u : List Z) :
    splitSum u (fun a b => (a.map z).prod * (b.map w).prod) =
      (u.map (z+w)).prod := by
  induction u with
  | nil => simp [splitSum]
  | cons x u ih =>
    rw [splitSum]
    simp only [List.map_cons,List.prod_cons,Pi.add_apply]
    have hz (a b : List Z) :
        z x * (a.map z).prod * (b.map w).prod =
          (a.map z).prod * (b.map w).prod * z x := by ring
    have hw (a b : List Z) :
        (a.map z).prod * (w x * (b.map w).prod) =
          (a.map z).prod * (b.map w).prod * w x := by ring
    simp only [hz,hw,split_mul,ih]
    ring

end LogRank.Jet
