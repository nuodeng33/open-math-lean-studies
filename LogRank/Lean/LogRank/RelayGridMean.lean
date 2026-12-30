module

public import LogRank.ParityPrice

/-! The even-grid estimate for restricted averages of a real kernel.
Taking absolute values after averaging over columns allows the guess
on each row to be made separately. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RelayGrid

open Finset Grid Signal FourTree LogRank.Positive

variable {X Y I J : Type} {T m : ℕ}

private theorem tangent {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (t : ℕ) :
    a^(t+1) + ((t:ℝ)+1) * a^t * (x-a) ≤ x^(t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := mul_le_mul_of_nonneg_right ih hx
    have hn : 0 ≤ ((t:ℝ)+1) * a^t * (x-a)^2 := by positivity
    push_cast
    simp only [pow_succ] at h hn ⊢
    linarith only [h,hn]

theorem mean_nonneg [Fintype X] {g : X → ℝ} (h : ∀ x, 0 ≤ g x) : 0 ≤ avg g :=
  div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

theorem even_mean [Fintype X] [Nonempty X] (g : X → ℝ) (he : Even T) :
    (avg fun x => |g x|)^T ≤ avg (fun x => g x ^ T) := by
  let a := avg fun x => |g x|
  have ha : 0 ≤ a := mean_nonneg fun _ => abs_nonneg _
  cases T with
  | zero => simp only [pow_zero,avg_const,le_refl]
  | succ t =>
    let c := ((t:ℝ)+1)*a^t
    have hh (x : X) : c * |g x| + (a^(t+1)-c*a) ≤ g x ^ (t+1) := by
      rw [← he.pow_abs (g x)]
      unfold c
      linarith only [tangent ha (abs_nonneg (g x)) t]
    have h := avg_le hh
    rw [avg_affine] at h
    change c*a + (a^(t+1)-c*a) ≤ _ at h
    exact le_trans (le_of_eq (by change a^(t+1) = _; ring)) h

theorem power_mean [Fintype X] [Nonempty X] (g : X → ℝ) (he : Even T) :
    (avg g)^T ≤ avg (fun x => g x ^ T) := by
  have h : |avg g| ≤ avg (fun x => |g x|) := by
    rw [avg,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ Fintype.card X)]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
  rw [← he.pow_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h _).trans (even_mean g he)

theorem restrict_mean [Fintype I] [Fintype X] [Nonempty I] [Nonempty X]
    (e : I → X) (hi : Function.Injective e)
    (hcard : Fintype.card X ≤ m * Fintype.card I)
    (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) :
    avg (fun i => g (e i)) ≤ (m:ℝ) * avg g := by
  classical
  have hs : ∑ i, g (e i) ≤ ∑ x, g x := by
    rw [← sum_image hi.injOn]
    exact sum_le_univ_sum_of_nonneg hg
  rw [avg,avg,← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (∑ x, g x) * (Fintype.card X:ℝ) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ (∑ x, g x) * ((m:ℝ)*Fintype.card I) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (sum_nonneg fun x _ => hg x)
    _ = _ := by ring

def panel [Fintype X] [Fintype Y] (F : X → Y → ℝ) (T : ℕ) : ℝ :=
  avg fun c : Fin T → Y => (avg fun x => ∏ j, F x (c j))^T

theorem panel_of_sign [Fintype X] [Fintype Y] (f : X → Y → Bool) (T : ℕ) :
    panel (fun x y => sign (f x y)) T = ParityGrid.moment f T := rfl

theorem panel_swap [Fintype X] [Fintype Y] (F : X → Y → ℝ) (T : ℕ) :
    panel (fun y x => F x y) T = panel F T := by
  unfold panel
  simp only [← ParityGrid.powers]
  rw [avg_comm]
  apply congrArg avg
  funext c
  apply congrArg avg
  funext a
  exact prod_comm

theorem restricted_panel [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    [Nonempty I] [Nonempty J] [Nonempty X] [Nonempty Y]
    (e : I → X) (d : J → Y) (hi : Function.Injective e) (hj : Function.Injective d)
    (hI : Fintype.card X ≤ m * Fintype.card I) (hJ : Fintype.card Y ≤ m * Fintype.card J)
    (F : X → Y → ℝ) (he : Even T) :
    (avg fun i => |avg (fun j => F (e i) (d j))|)^(T*T) ≤
      (m:ℝ)^T * ((m:ℝ)^T * panel F T) := by
  let g (x : X) := avg fun j => F x (d j)
  let h (c : Fin T → Y) := avg fun x => ∏ j, F x (c j)
  let lift (c : Fin T → J) := fun j => d (c j)
  have hinj : Function.Injective lift := fun _ _ eq => funext fun j => hj (congrFun eq j)
  have hcard : Fintype.card (Fin T → Y) ≤ m^T * Fintype.card (Fin T → J) := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,← mul_pow]
    exact Nat.pow_le_pow_left hJ _
  have hh : avg (fun x => g x ^ T) = avg fun c => h (lift c) := by
    unfold g h lift
    simp only [← ParityGrid.powers]
    exact avg_comm _
  have h₁ := (even_mean (fun i => g (e i)) he).trans
    (restrict_mean e hi hI (fun x => g x ^ T) (fun _ => he.pow_nonneg _))
  rw [hh] at h₁
  have h₂ := (power_mean (fun c => h (lift c)) he).trans
    (restrict_mean lift hinj hcard (fun c => h c ^ T) (fun _ => he.pow_nonneg _))
  rw [Nat.cast_pow] at h₂
  rw [pow_mul]
  apply (pow_le_pow_left₀ (he.pow_nonneg _) h₁ T).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

end LogRank.RelayGrid
