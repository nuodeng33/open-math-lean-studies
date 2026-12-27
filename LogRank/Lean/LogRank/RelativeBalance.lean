module

public import LogRank.EdgeCriterion

/-!
A probability distribution on pairs. The two coordinates need not
be independent. A symmetric table permits a symmetric witness.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Positive

open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {w : X → Y → ℝ} {H : ℕ} {C : ℝ}

def Quiet (f : X → Y → Bool) (H : ℕ) (w : X → Y → ℝ) : Prop :=
  ∀ b S T, (2:ℝ)^H * box (reward H f b w) S T < mass w

def Balanced (f : X → Y → Bool) (H : ℕ) (w : X → Y → ℝ) : Prop :=
  ∀ S T, (2:ℝ)^H * ((2*H+1)*|box (fun x y => sign (f x y) * w x y) S T|
    - box w S T) < 2

theorem missing_edge :
    ¬ Edge f H H C ↔ ∃ w, (∀ x y, 0 ≤ w x y) ∧ Smooth w C ∧ Quiet f H w := by
  unfold Edge Quiet
  simp_rw [← vote_box]
  push Not
  rfl

theorem Quiet.pos (h : Quiet f H w) : 0 < mass w := by
  simpa [box] using h false ∅ ∅

theorem mass_scale (w : X → Y → ℝ) (c : ℝ) :
    mass (c • w) = c * mass w := by
  simp only [mass,box,mul_sum,Pi.smul_apply,smul_eq_mul]

omit [Fintype X] [Fintype Y] in
theorem reward_scale (f : X → Y → Bool) (H : ℕ) (b : Bool) (w : X → Y → ℝ)
    (c : ℝ) (S : Finset X) (T : Finset Y) :
    box (reward H f b (c • w)) S T = c * box (reward H f b w) S T := by
  simp only [box,reward,mul_sum,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem Quiet.normalize (h : Quiet f H w) (hs : Smooth w C) (hp : ∀ x y, 0 ≤ w x y) :
    let p := (mass w)⁻¹ • w
    (∀ x y, 0 ≤ p x y) ∧ mass p = 1 ∧ Smooth p C ∧ Quiet f H p := by
  have he := h.pos
  have hi := inv_pos.mpr he
  refine ⟨fun x y => mul_nonneg hi.le (hp x y),?_,?_,?_⟩
  · rw [mass_scale,inv_mul_cancel₀ he.ne']
  · intro x y
    rw [mass_scale,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm,
      mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hs x y) hi.le
  intro b S T
  rw [mass_scale,reward_scale,mul_left_comm]
  exact mul_lt_mul_of_pos_left (h b S T) hi

omit [Fintype X] [Fintype Y] in
theorem box_rewards (f : X → Y → Bool) (w : X → Y → ℝ) (H : ℕ) (b : Bool)
    (S : Finset X) (T : Finset Y) :
    2*box (reward H f b w) S T =
    (2*(H:ℝ)+1)*(sign b * box (fun x y => sign (f x y) * w x y) S T) - box w S T := by
  simp only [box,reward,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  cases b <;> cases f x y <;> simp [sign] <;> ring

theorem quiet_iff_balanced (hm : mass w = 1) : Quiet f H w ↔ Balanced f H w := by
  constructor
  · intro h S T
    have hh (b) := mul_lt_mul_of_pos_left (h b S T) (by norm_num : (0:ℝ) < 2)
    simp_rw [mul_left_comm (2:ℝ) ((2:ℝ)^H),box_rewards,hm,mul_one] at hh
    rcases le_total 0 (box (fun x y => sign (f x y) * w x y) S T) with he|he
    · rw [abs_of_nonneg he]
      simpa [sign] using hh true
    rw [abs_of_nonpos he]
    simpa [sign] using hh false
  intro h b S T
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_left_comm (2:ℝ) ((2:ℝ)^H),box_rewards,hm,mul_one]
  apply lt_of_le_of_lt _ (h S T)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cases b
  · simpa [sign] using neg_le_abs (box (fun x y => sign (f x y) * w x y) S T)
  simpa [sign] using le_abs_self (box (fun x y => sign (f x y) * w x y) S T)

end LogRank.Positive
