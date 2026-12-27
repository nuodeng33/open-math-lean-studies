module

public import LogRank.RetainedLaw

/-! Explicit normalization on the subtype, accounting for the
change of uniform reference cardinality. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a w : I → ℝ} {c z : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

variable {d : ℝ}

theorem retain_set (hp : Law p) (h : ∀ x, 0 < p x)
    (S : Finset X) (hm : 1/2 ≤ weight p S) (hd : 1-weight p S ≤ d) :
    ∃ a, Retained (Subtype.val : ↥S → X) a p d := by
  classical
  have hs : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hm
    norm_num [weight] at hm
  let _ := hs.to_subtype
  let m := weight p S
  have hh : 0 < m := weight_pos h hs
  let N := (Fintype.card X:ℝ)
  let M := (Fintype.card ↥S:ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hu : 0 < M := by unfold M; positivity
  let w (x : ↥S) := M/(m*N)*p x
  have hw : ∀ x, 0 < w x := fun x => mul_pos (by positivity) (h _)
  have he (g : X → ℝ) :
      m * mean w (g ∘ Subtype.val) = (∑ i ∈ S, p i * g i)/N := by
    have ht : (∑ i : ↥S, p i.val * g i.val) = ∑ i ∈ S, p i * g i :=
      S.sum_attach (fun i => p i * g i)
    change m * ((∑ i : ↥S, (M/(m*N)*p i.val)*g i.val) / M) = _
    simp only [mul_assoc,← mul_sum,ht]
    field_simp
  have ha : Law w := by
    refine ⟨fun i => (hw i).le,?_⟩
    have hx := he (fun _ => 1)
    simp only [mean,avg,Function.comp_apply,mul_one] at hx
    change m*((∑ i, w i)/M) = m at hx
    exact (div_eq_one_iff_eq hu.ne').mp (mul_left_cancel₀ hh.ne' (hx.trans (mul_one _).symm))
  refine ⟨w,retain_from_mass hp h ha hw hm (hp.weight_range S).2 hd (fun g hg => ?_)⟩
  exact (he g).trans_le (div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => mul_nonneg (hp.pos i) (hg i))) hn.le)

end LogRank.Signal
