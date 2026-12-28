module

public import LogRank.CurveProfit

/-! The supremum at each incoming point can be approximated
independently. The resulting inequality is exact and requires
neither attainment nor a degree bound on the maximizing paths. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Polynomial
variable {n d k r : ℕ} {a b M : ℝ} {P : ℝ[X]}

variable {g : Curve r} {p q : Vec r} {L : Set (Vec r)} {σ : ℝ}

variable {I : Type} [Fintype I] {w : I → ℝ} {G : I → Curve r}

variable {P Q : I → Vec r}

variable {R : I → ℝ} {b₀ : ℝ}

theorem center_unit (hw : Paths.Mass w) (hp : ∀ i, unit (P i)) :
    unit (center w P) := fun j => abs_avg_le hw (fun i => hp i j)

theorem center_good (hw : Paths.Mass w) (hp : ∀ i, Good L (P i)) :
    Good L (center w P) := by
  refine ⟨center_unit hw (fun i => (hp i).1),fun q h => ?_⟩
  rw [dot_center]
  exact abs_avg_le hw (fun i => (hp i).2 q h)

theorem near_bid (hp : Good L p) (q : Vec r) (σ : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ g, Accept L p g ∧ potential L σ p q - ε < value σ q g := by
  obtain ⟨v,⟨g,hg,heq⟩,hv⟩ := exists_lt_of_lt_csSup (bids_nonempty hp q σ)
    (sub_lt_self (sSup (bids L σ p q)) he)
  exact ⟨g,hg,heq ▸ hv⟩

theorem avg_mono (hw : Paths.Mass w) {a b : I → ℝ} (h : ∀ i, a i ≤ b i) :
    avg w a ≤ avg w b :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw.1 _)

theorem avg_sub (hw : Paths.Mass w) (a : I → ℝ) (b : ℝ) :
    avg w (fun i => a i - b) = avg w a - b := by
  unfold avg
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hw.2,one_mul]

theorem upper (hw : Paths.Mass w) (hp : ∀ i, Good L (P i))
    (e : ∀ G : I → Curve r, (∀ i, Accept L (P i) (G i)) → avg w (fun i => value σ q (G i)) ≤ b₀) :
    avg w (fun i => potential L σ (P i) q) ≤ b₀ := by
  by_contra! hn
  let a := fun i => potential L σ (P i) q
  let ε := (avg w a - b₀)/2
  have h₀ : b₀ < avg w a := hn
  have he : 0 < ε := by unfold ε;linarith
  choose G ha hg using fun i => near_bid (hp i) q σ he
  have hh := (avg_mono hw fun i => (hg i).le).trans (e G ha)
  rw [avg_sub hw a ε] at hh
  unfold ε at hh
  linarith only [hh,h₀]

theorem reward (hw : Paths.Mass w) (hp : ∀ i, Good L (P i))
    (hq : ∀ i, unit (Q i)) (hl : ∀ i, Q i ∈ L) (hs : |σ| ≤ 1) :
    avg w (fun i => potential L σ (P i) (center w Q)) + σ * gain w P Q ≤
      avg w (fun i => potential L σ (center w P) (Q i)) := by
  rw [← le_sub_iff_add_le]
  apply upper hw hp
  intro G ha
  rw [le_sub_iff_add_le,← turn_profit hw ha]
  exact avg_mono hw fun i => le_potential hs (hq i) (hl i) (admissible hw ha i)

end LogRank.Saddle
