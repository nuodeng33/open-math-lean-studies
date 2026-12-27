module

public import LogRank.VoteEnergy

/-!
A common rescaling of both vote counts. Points with small
shortfall supply a large multiplicative gap. The remaining
points are controlled by the energy bound.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Positive

variable {X Y : Type} {f : X → Y → Bool} {G : Bool → X → Y → ℝ}
    {B h r n : ℕ}

def positions (B h : ℕ) := 8 * 2^h * B
def degree (B r : ℕ) := B*(height (2*r)+1)
def cap (B h r : ℕ) :=
  32*r*(positions B h)^degree B r*(1+2^h*(B+1))^2

theorem positions_le (B h : ℕ) : positions B h ≤ 2^(h+3+B) := by
  rw [positions,pow_add,pow_add 2 h,Nat.mul_comm 8]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le

theorem cap_pos (h : ℕ) (hb : 0 < B) (hr : 0 < r) : 0 < cap B h r := by
  unfold cap positions
  positivity

def adjusted (B h n : ℕ) (G : Bool → X → Y → ℝ) (b : Bool) (x : X) (y : Y) :=
  (positions B h:ℝ)/n * G b x y

theorem Tally.adjust_cost (ht : Tally G n) (hn : 0 < n) (B h : ℕ) (b : Bool) :
    Cost (adjusted B h n G b) ((2:ℝ)^(h+3+B)) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hc := Cost.separable (fun _ : X => (positions B h:ℝ)/n) (fun _ : Y => (1:ℝ))
    (fun _ => by positivity) (fun _ => zero_le_one) (a := (positions B h:ℝ)/n)
      (fun _ _ => (mul_one _).le) (by positivity)
  have he : adjusted B h n G b =
      (fun _ : X => fun _ : Y => ((positions B h:ℝ)/n) * 1) * G b := by
    funext x y
    simp only [adjusted,Pi.mul_apply,mul_one]
  rw [he]
  apply (hc.product (ht b).1 (Nat.cast_nonneg _)).mono
  rw [div_mul_cancel₀ _ hp.ne']
  exact_mod_cast positions_le B h

theorem Tally.adjust_range (ht : Tally G n) (hn : 0 < n)
    (B h : ℕ) (b : Bool) (x : X) (y : Y) :
    0 ≤ adjusted B h n G b x y ∧ adjusted B h n G b x y ≤ positions B h := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hn' : (0:ℝ) ≤ (positions B h:ℝ)/n := by positivity
  exact ⟨mul_nonneg hn' ((ht b).2 x y).1,
    (mul_le_mul_of_nonneg_left ((ht b).2 x y).2 hn').trans_eq (div_mul_cancel₀ _ hp.ne')⟩

theorem good_point (ht : Tally G n) (hn : 0 < n) (hb : 0 < B)
    {x : X} {y : Y} (hq : 2*shortfall f B h n G x y ≤ n) :
    4 ≤ adjusted B h n G (f x y) x y ∧
      ((B:ℝ)+1)*adjusted B h n G (!(f x y)) x y ≤
        B*adjusted B h n G (f x y) x y := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hB : (0:ℝ) < B := by exact_mod_cast hb
  have h₁ : 2 * residual f B h n G x y ≤ n :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans hq
  unfold residual at h₁
  have h₂ : (0:ℝ) ≤ ((B:ℝ)+1)*G (!(f x y)) x y :=
    mul_nonneg (by positivity) ((ht _).2 x y).1
  have h₃ : (0:ℝ) < 2^h := by positivity
  constructor
  · unfold adjusted
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,positions]
    push_cast
    linarith only [h₁,mul_nonneg h₃.le h₂]
  have he : ((B:ℝ)+1)*G (!(f x y)) x y ≤ B*G (f x y) x y := by
    apply le_of_mul_le_mul_left _ h₃
    linarith only [h₁,hp]
  unfold adjusted
  rw [mul_left_comm,mul_left_comm (B:ℝ)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end LogRank.Positive
