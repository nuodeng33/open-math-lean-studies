module

public import LogRank.PairEstimateUnit

/-! One ordering of the pairs handles all exceptional intersections. Bad vertices contribute exactly zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairEstimate

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw PairBand PairMoment PairBlock PairCut
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype Z] {f : X → Y → Bool} {w : Bool}
  {u : Matrix Y Z ℝ} {Q : X → Matrix Z Z ℝ}
variable [Fintype I] {v : Matrix X I ℝ} {P : Y → Matrix I I ℝ}

variable {F : X → Y → ℝ} {i x : X}

theorem erase (hq : Cuts f w p δ u Q) (h : i ∉ good f w p δ ∨ x ∉ good f w p δ) :
    mass (moment F (restrictTo Q u) (restrictTo P v) i x) = 0 := by
  have hh : moment F (restrictTo Q u) (restrictTo P v) i x = 0 := by
    ext j k
    rcases h with hi|hx
    · simp [moment,PairMoment.outer,PairBlock.restrictTo,PairBand.send,hq.zero _ hi,mean,Moment.avg]
    simp [moment,PairMoment.outer,PairBlock.restrictTo,PairBand.send,hq.zero _ hx,mean,Moment.avg]
  rw [hh];simp [mass]

variable [Nonempty X] [Nonempty Y]

theorem aggregate (hf : Surface f w p δ n) (hu : UnitRows u) (hv : UnitRows v)
    (hq : Cuts f w p δ u Q) (hp : Cuts (Function.swap f) w p δ v P)
    (ht : ∀ i y, |F i y| ≤ 1) {g : X → X → ℝ} (hg : ∀ i x, 0 ≤ g i x)
    (hh : ∀ i ∈ good f w p δ, ∀ x ∈ good f w p δ, i ∉ exceptions f w p δ x →
      mass (moment F (restrictTo Q u) (restrictTo P v) i x) ≤ g i x) :
    PairBlock.fourth F (restrictTo Q u) (restrictTo P v) ≤
      mean (fun x => mean (fun i => g i x)) + 2*PairLaw.tiny n := by
  rw [← PairLaw.const (X := X) (2*PairLaw.tiny n),← plus]
  apply PairLaw.mono
  intro x
  by_cases hx : x ∈ good f w p δ
  · apply le_trans _ (add_le_add_right (hf.rare hx) _)
    rw [← chance,← plus]
    apply PairLaw.mono
    intro i
    by_cases hi : i ∈ good f w p δ
    · by_cases he : i ∈ exceptions f w p δ x
      · rw [ind,ite_eq_left he]
        exact (pair_bound hu hv hq hp ht i x).trans (le_add_of_nonneg_left (hg i x))
      exact (hh i hi x hx he).trans (le_add_of_nonneg_right (ind_nn _ _))
    rw [erase hq (Or.inl hi)]
    exact add_nonneg (hg _ _) (ind_nn _ _)
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (by norm_num) (tiny_pos n).le))
  exact PairLaw.mono fun i => (erase hq (Or.inr hx)).le.trans (hg i x)

end LogRank.PairEstimate
