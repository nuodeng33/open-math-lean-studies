module

public import LogRank.ScaledEntropy

/-! Pulling a likelihood back to a smaller domain can change its
mass. Both that mass and the mass-weighted divergence are controlled. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a : I → ℝ} {c : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

theorem normalize_likelihood (hp : Law p) (h : ∀ x, 0 < p x)
    {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∃ w : X → ℝ, Law w ∧ (∀ x, g x = mean p g * (w x / p x)) ∧
      mean p g * relative w p ≤ mean p (loss ∘ g) := by
  rcases (mean_nonneg hp hg).eq_or_lt with hm|hm
  · have he x : g x = 0 := by
      by_contra hn
      have ht := mul_pos (h x) (lt_of_le_of_ne (hg x) (Ne.symm hn))
      have hs := single_le_sum (f := fun i => p i*g i)
        (fun i _ => mul_nonneg (hp.pos i) (hg i)) (mem_univ x)
      exact hm.not_lt (show 0 < mean p g from div_pos (ht.trans_le hs) (by positivity))
    refine ⟨p,hp,fun x => by rw [he x,← hm,zero_mul],?_⟩
    rw [relative_self,mul_zero]
    exact mean_nonneg hp fun x => loss_nonneg (hg x)
  let w (x : X) := p x*g x/mean p g
  have hw : Law w := by
    refine ⟨fun i => _root_.div_nonneg (mul_nonneg (hp.pos i) (hg i)) hm.le,?_⟩
    unfold w
    rw [← sum_div,div_eq_iff hm.ne',mean,avg,mul_div_cancel₀ _ (by positivity)]
  have he x : g x = mean p g * (w x / p x) := by
    unfold w
    field_simp [(h x).ne']
  refine ⟨w,hw,he,?_⟩
  have hc : loss ∘ g = fun x => loss (mean p g*(w x/p x)) :=
    funext fun x => congrArg loss (he x)
  rw [hc,scaled_loss hp h hw hm]
  exact le_add_of_nonneg_right (loss_nonneg hm.le)

theorem Lifted.transfer (t : Lifted l a p) (hu : Law u) :
    ∃ (m : ℝ) (w : I → ℝ), 0 ≤ m ∧ m ≤ 2 ∧ Law w ∧
      (∀ i, u (l i)/p (l i) = m*(w i/a i)) ∧ m * relative w a ≤ 2 * relative u p := by
  have hg : ∀ x, 0 ≤ (u / p) x := fun i => _root_.div_nonneg (hu.pos i) (t.full.pos i)
  obtain ⟨w,hw,he,hc⟩ := normalize_likelihood (g := (u/p) ∘ l) t.small t.source (fun i => hg (l i))
  have hs := t.control (u / p) hg
  rw [likelihood_mean t.target hu,mul_one] at hs
  have hb := t.control (loss ∘ (u / p)) (fun i => loss_nonneg (hg i))
  rw [likelihood_loss t.full t.target hu] at hb
  exact ⟨_,w,mean_nonneg t.small (fun i => hg (l i)),hs,hw,he,hc.trans hb⟩

end LogRank.Signal
