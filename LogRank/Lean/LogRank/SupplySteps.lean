module

public import LogRank.MarginalFit

/-!
Use fixed unit increments with the number of steps determined
before any laws are selected. A weak upper bound on each vote
includes the empty partial sum.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Coupling

open LogRank.Positive Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
    {u v : X → Y → ℝ} {f : X → Y → Bool} {H B J m : ℕ}

structure Partial (f : X → Y → Bool) (H B J m : ℕ) (p : X → ℝ) (q : Y → ℝ)
    (u : X → Y → ℝ) : Prop where
  pos : ∀ x y, 0 ≤ u x y
  count : mass u = m
  left : ∀ x, row u x ≤ (B:ℝ)*J*p x
  right : ∀ y, col u y ≤ (B:ℝ)*J*q y
  bound : ∀ x y, u x y ≤ (m:ℝ)*J*(B:ℝ)^2*(p x*q y)
  test : ∀ b S T, (2:ℝ)^(2*H) * box (reward (2*H) f b u) S T ≤ m

omit [Fintype X] [Fintype Y] in
theorem reward_add (H : ℕ) (f : X → Y → Bool) (b : Bool) (u v : X → Y → ℝ) :
    reward H f b (u+v) = reward H f b u + reward H f b v := by
  funext x y
  simp only [reward,Pi.add_apply,add_mul]

theorem supply_steps [Nonempty X] [Nonempty Y] (h : Supply f H B J)
    (hp : Prior p B) (hq : Prior q B) (hj : 0 < J)
    (hm : m+2*J ≤ B*J) : ∃ u, Partial f H B J m p q u := by
  induction m with
  | zero =>
    refine ⟨0,fun _ _ => le_rfl,by simp [mass,box],fun x => ?_,fun y => ?_,?_,?_⟩
    · simp only [row,Pi.zero_apply,sum_const_zero]
      exact mul_nonneg (by positivity) (hp.pos x)
    · simp only [col,Pi.zero_apply,sum_const_zero]
      exact mul_nonneg (by positivity) (hq.pos y)
    · simp
    simp [reward,box]
  | succ m ih =>
    have hm' : m+2*J ≤ B*J := by omega
    have hu : (m:ℝ)+2*J ≤ (B:ℝ)*J := by exact_mod_cast hm'
    obtain ⟨u,hw⟩ := ih hm'
    obtain ⟨A,ha,hA⟩ := available hp (r := row u)
      (fun x => sum_nonneg fun y _ => hw.pos x y) hj (by rw [mass_row,hw.count]; exact hu)
    obtain ⟨D,hd,hD⟩ := available hq (r := col u)
      (fun y => sum_nonneg fun x _ => hw.pos x y) hj (by rw [mass_col,hw.count]; exact hu)
    obtain ⟨v,hv⟩ := h A D ha hd
    obtain ⟨hr,hc,hb⟩ := hv.fits hj hp hq hw.pos hw.left hw.right hA hD
    refine ⟨u+v,fun x y => add_nonneg (hw.pos x y) (hv.pos x y),?_,hr,hc,?_,?_⟩
    · rw [mass,box_add,← mass,← mass,hw.count,hv.one,Nat.cast_succ]
    · intro x y
      rw [Pi.add_apply,Pi.add_apply,Nat.cast_succ]
      exact (add_le_add (hw.bound x y) (hb x y)).trans_eq (by ring)
    intro b S T
    rw [reward_add,box_add,mul_add,Nat.cast_succ,← hv.one]
    exact add_le_add (hw.test b S T) (hv.test b S T).le

end LogRank.Coupling
