module

public import LogRank.GibbsSquare

/-! A calibrated table of positive energy cannot have arbitrarily
small minority mass at a fixed ordinary rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a w : I → ℝ} {c z : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

open Correlation

omit [Nonempty Y] in
theorem variation_pos (hp : Law p) (W : X → Y → ℝ) (q : Y → ℝ) :
    0 ≤ variation W p q := by
  rw [variation,expectation_field]
  let g := field W q
  let m := mean p g
  have hs : 0 ≤ mean p (fun x => (g x - m)^2) :=
    mean_nonneg hp (fun _ => sq_nonneg _)
  have he : ∑ x, p x * g x = (Fintype.card X:ℝ)*m :=
    (mul_div_cancel₀ _ (by positivity : (Fintype.card X:ℝ) ≠ 0)).symm
  have ht x : p x * (g x - m)^2 = p x*g x^2 - 2*m*(p x*g x) + p x*m^2 := by ring
  have hu := hs
  rw [mean,avg,le_div_iff₀ (by positivity),zero_mul] at hu
  simp only [ht,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,hp.total,he] at hu
  change 0 ≤ (∑ x, p x*g x^2)/Fintype.card X - m^2
  rw [sub_nonneg,le_div_iff₀ (by positivity)]
  linarith only [hu]

theorem Quiet.energy_le {e : ℝ} (hc : Quiet f b e H p q) :
    interaction (bad f b) p q ≤ e := by
  have ht := variation_pos hc.best.right (Function.swap (bad f b)) p
  unfold interaction
  linarith only [ht,variation_pos hc.best.left (bad f b) q,
    sq_nonneg (expectation (bad f b) p q),hc.rates.2]

theorem Quiet.floor {e : ℝ} (hc : Quiet f b e H p q) (hh : 512 ≤ H) :
    1 ≤ ((bitMatrix f).rank:ℝ)*e := by
  have ht : Restrained f b p q 1 := fun u v => hc.ratio hh (by omega)
  have hz := ht.rank_energy hc.best.left hc.best.right hc.rows hc.cols
    (by linarith only [hc.pos,hc.kept hh])
  rw [Nat.cast_one,one_pow] at hz
  exact hz.trans (mul_le_mul_of_nonneg_left hc.energy_le (Nat.cast_nonneg _))

end LogRank.Signal
