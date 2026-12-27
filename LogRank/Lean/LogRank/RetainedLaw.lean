module

public import LogRank.ChargeFloor

/-! Conditioning on a set of large probability. Expectations of
the unit interval change by at most the removed mass. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a w : I → ℝ} {c z : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

structure Retained (l : I → X) (a : I → ℝ) (p : X → ℝ) (d : ℝ) : Prop
    extends Lifted l a p where
  close : ∀ g : X → ℝ, (∀ x, g x ∈ Set.Icc (0:ℝ) 1) →
    |mean a (g ∘ l) - mean p g| ≤ d

theorem mean_compl (hp : Law p) (g : X → ℝ) :
    mean p (fun x => 1 - g x) = 1 - mean p g := by
  simp only [mean,avg,mul_sub,mul_one,sum_sub_distrib,hp.total,sub_div,
    div_self (by positivity : (Fintype.card X:ℝ) ≠ 0)]

theorem mean_unit (hp : Law p) {g : X → ℝ} (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    mean p g ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mean_nonneg hp fun i => (hg i).1,
    (mean_mono hp (g := g) (h := fun _ => 1) (fun x => (hg x).2)).trans_eq (mean_one hp)⟩

theorem retain_from_mass (hp : Law p) (h : ∀ i, 0 < p i)
    (ha : Law a) (hs : ∀ i, 0 < a i) {m d : ℝ} (hm : 1/2 ≤ m) (hz : m ≤ 1)
    (hd : 1-m ≤ d)
    (e : ∀ g : X → ℝ, (∀ x, 0 ≤ g x) → m * mean a (g ∘ l) ≤ mean p g) :
    Retained l a p d := by
  have above (g : X → ℝ) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
      mean a (g ∘ l) - mean p g ≤ d := by
    have ht := (mean_unit ha (g := g ∘ l) fun i => hg (l i)).2
    linarith only [hd,e g (fun i => (hg i).1),
      mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hz)]
  refine ⟨⟨ha,hs,hp,h,fun g hg => ?_⟩,fun g hg => abs_le.mpr ⟨?_,above g hg⟩⟩
  · have ht := mean_nonneg ha (g := g ∘ l) (fun i => hg (l i))
    linarith only [mul_le_mul_of_nonneg_right hm ht,e g hg]
  have ht := above (fun i => 1 - g i) (fun i =>
    ⟨sub_nonneg.mpr (hg i).2,sub_le_self _ (hg i).1⟩)
  change mean a (fun i => 1 - (g ∘ l) i) - _ ≤ _ at ht
  rw [mean_compl ha,mean_compl hp] at ht
  linarith only [ht]

end LogRank.Signal
