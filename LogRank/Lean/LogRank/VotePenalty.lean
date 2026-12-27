module

public import LogRank.VoteScale

/-! Keep one explicit error term for cells where the final vote
margin is small. No estimate is made by dropping these cells. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Positive

variable {X Y : Type} {f : X → Y → Bool} {G : Bool → X → Y → ℝ} {B h r n : ℕ}

theorem margin_compare {u v : ℝ} (hb : 0 < B) (hu : 0 ≤ u)
    (hv : 1 ≤ v) (hg : ((B:ℝ)+1)*u ≤ B*v) (r : ℕ) :
    2*((2*r:ℕ):ℝ)*u^degree B r ≤ v^degree B r := by
  let F : Unit → Unit → Bool := fun _ _ => true
  let Z : Bool → Unit → Unit → ℝ := fun b _ _ => if b then v else u
  have hm : Margin F Z B := fun _ _ => ⟨hv,hu,hg⟩
  have hh := (hm.wins hb (2*r)).2.1
  simpa only [degree,rowCost,F,Z,Fintype.sum_unique,Bool.not_true,ite_true,
    Bool.false_eq_true,ite_false] using hh

private theorem favorable {u v : ℝ} (hb : 0 < B) (hu : 0 ≤ u)
    (hv : 4 ≤ v) (hg : ((B:ℝ)+1)*u ≤ B*v) (r : ℕ) :
    2 + 2*r*u^degree B r ≤ v^degree B r := by
  have he := margin_compare hb hu (show 1 ≤ v by linarith) hg r
  push_cast at he
  have hd : 1 ≤ degree B r := Nat.mul_pos hb (Nat.succ_pos _)
  have hh := pow_le_pow_right₀ (show 1 ≤ v by linarith) hd
  rw [pow_one] at hh
  linarith only [hv,hh,he]

private theorem unfavorable {u q P : ℝ} {r n t : ℕ}
    (hr : 1 ≤ r) (hp : 1 ≤ P) (hu : 0 ≤ u) (he : u ≤ P)
    (hq : (n:ℝ) ≤ 2*q) :
    (n:ℝ)^2*(2+2*r*u^t) ≤ 16*r*P^t*q^2 := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h₁ : (1:ℝ) ≤ r*P^t := one_le_mul_of_one_le_of_one_le hr' (one_le_pow₀ hp)
  have h₂ : (2:ℝ)+2*r*u^t ≤ 4*r*P^t := by
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu he t) (Nat.cast_nonneg r)
    linarith only [h₁,hm]
  have h₃ : (n:ℝ)^2 ≤ (2*q)^2 := pow_le_pow_left₀ (by positivity) hq _
  exact (mul_le_mul h₃ h₂ (by positivity) (by positivity)).trans_eq (by ring)

theorem penalty (ht : Tally G n) (hn : 0 < n) (hb : 0 < B) (hr : 1 ≤ r)
    (h : ℕ) (f : X → Y → Bool) (x : X) (y : Y) :
    let H := adjusted B h n G
    let t := degree B r
    (n:ℝ)^2*(2+2*r*H (!(f x y)) x y ^ t) ≤
      (n:ℝ)^2*H (f x y) x y ^ t +
        16*r*(positions B h:ℝ)^t * shortfall f B h n G x y ^ 2 := by
  have hu := ht.adjust_range hn B h (!(f x y)) x y
  have hv := ht.adjust_range hn B h (f x y) x y
  rcases le_total (2 * shortfall f B h n G x y) n with hq|hq
  · have hh := good_point ht hn hb hq
    exact (mul_le_mul_of_nonneg_left (favorable hb hu.1 hh.1 hh.2 r) (sq_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  have hp : 1 ≤ positions B h := by
    change 0 < positions B h
    unfold positions
    positivity
  exact (unfavorable (t := degree B r) hr (by exact_mod_cast hp) hu.1 hu.2 hq).trans
    (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (pow_nonneg hv.1 _)))

end LogRank.Positive
