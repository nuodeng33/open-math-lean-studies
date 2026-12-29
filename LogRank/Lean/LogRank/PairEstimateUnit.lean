module

public import LogRank.PairCutFloor

/-! Uniform bounds on individual pairs, including those where either vertex has been discarded. -/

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

variable {i x : X} {y : Y} {F : X → Y → ℝ}

theorem pair_le {l r : I → ℝ} (hl : l ⬝ᵥ l ≤ 1) (hr : r ⬝ᵥ r ≤ 1) :
    |l ⬝ᵥ r| ≤ 1 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs,one_pow]
  exact (cs _ _).trans ((mul_le_of_le_one_right (nn _) hr).trans hl)

theorem point (hq : Cuts f w p δ u Q) (hu : UnitRows u) (i x : X) (y : Y) :
    |restrictTo Q u i y ⬝ᵥ restrictTo Q u x y| ≤ 1 :=
  pair_le (((hq.proj i).short _).trans (hu _)) (((hq.proj x).short _).trans (hu _))

theorem side (hp : Cuts (Function.swap f) w p δ v P) (hv : UnitRows v) (i x : X) (y : Y) :
    |restrictTo P v y i ⬝ᵥ restrictTo P v y x| ≤ 1 :=
  pair_le (((hp.proj y).short _).trans (hv _)) (((hp.proj y).short _).trans (hv _))

theorem pair_bound [Nonempty Y] (hu : UnitRows u) (hv : UnitRows v)
    (hq : Cuts f w p δ u Q) (hp : Cuts (Function.swap f) w p δ v P)
    (ht : ∀ i y, |F i y| ≤ 1) (i x : X) :
    mass (moment F (restrictTo Q u) (restrictTo P v) i x) ≤ 1 := by
  let g := coefficient F (restrictTo P v) i x
  have hg (y : Y) : |g y| ≤ 1 := by
    unfold g coefficient
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (side hp hv i x y)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (ht x y)).trans (ht i y))
  rw [moment,PairMoment.fourth]
  apply PairLaw.cap
  intro y
  apply PairLaw.cap
  intro j
  apply (le_abs_self _).trans
  simp only [abs_mul]
  have he (r : X) : |restrictTo Q u r y ⬝ᵥ restrictTo Q u r j| ≤ 1 :=
    pair_le (((hq.proj r).short _).trans (hu _)) (((hq.proj r).short _).trans (hu _))
  exact (mul_le_of_le_one_right (by positivity) (he x)).trans
    ((mul_le_of_le_one_right (by positivity) (he i)).trans
     ((mul_le_of_le_one_right (abs_nonneg _) (hg j)).trans (hg y)))

end LogRank.PairEstimate
