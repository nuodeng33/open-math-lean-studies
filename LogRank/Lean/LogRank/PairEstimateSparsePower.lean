module

public import LogRank.PairEstimateFee

/-! The rare-color fourth moment retains three powers of the actual density. No term is paid once per input. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairEstimate

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle hiding restrictTo tiny
open Real Moment JointPick PairLaw PairBand PairMoment PairBlock PairCut
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype Z] {f : X → Y → Bool} {w : Bool}
  {u : Matrix Y Z ℝ} {Q : X → Matrix Z Z ℝ}
variable [Fintype I] {v : Matrix X I ℝ} {P : Y → Matrix I I ℝ}

variable [Nonempty X] [Nonempty Y] {i x : X} {y : Y}

def factor (a p δ : ℝ) := a*(2*p^2+2*δ*p) + δ^2*(4*a*p)

omit [Nonempty X] in
theorem sparse_cell (hf : Surface f w p δ n)
    (hu : Band u a μ (δ^2) n) (hv : Band v b μ (δ^2) n)
    (hq : LocalCuts f w p δ a u Q) (hp : Cuts (Function.swap f) w p δ v P)
    (hi : i ∈ good f w p δ) (hx : x ∈ good f w p δ)
    (he : i ∉ exceptions f w p δ x) :
    mass (moment (hit f w) (restrictTo Q u) (restrictTo P v) i x) ≤
      factor a p δ * mean (fee f w v P i x) + 2*(4*a*p)*PairLaw.tiny n := by
  let g := fun y => hit f w i y*hit f w x y
  let h := fun y => restrictTo P v y i ⬝ᵥ restrictTo P v y x
  have hg (y : Y) : 0 ≤ g y := mul_nonneg (hit_nn _ _ _ _) (hit_nn _ _ _ _)
  have h₀ := short_row hq hf hu.pos.le hi (g := g)
    (fun y => mul_le_of_le_one_right (hit_nn _ _ _ _) (hit_le _ _ _ _))
  have h₁ := short_row hq hf hu.pos.le hx (g := g)
    (fun y => mul_le_of_le_one_left (hit_nn _ _ _ _) (hit_le _ _ _ _))
  have ht := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hu.pos.le) hf.pos.le
  have hl := PairMoment.sparse (h := h) hu (sq_nonneg _) ht hg (fee_le hp hv.unit i x)
    (hq.proj i) (hq.proj x) h₀ h₁
  have hd : a*mean g + δ^2*(4*a*p) ≤ factor a p δ :=
    add_le_add_left (mul_le_mul_of_nonneg_left (hf.meet hi hx he) hu.pos.le) _
  exact hl.trans (add_le_add_left (mul_le_mul_of_nonneg_right hd
    (nn_of (fee_nn f w v P i x))) _)

theorem sparse (hf : Surface f w p δ n)
    (hu : Band u a μ (δ^2) n) (hv : Band v b μ (δ^2) n)
    (hq : LocalCuts f w p δ a u Q) (hp : LocalCuts (Function.swap f) w p δ b v P) :
    PairBlock.fourth (hit f w) (restrictTo Q u) (restrictTo P v) ≤
      factor a p δ * (4*b*p^2) + 2*(4*a*p)*PairLaw.tiny n + 2*PairLaw.tiny n := by
  have ha := hu.pos
  have ht := hf.pos
  have hd := hf.tol
  have he := tiny_pos n
  have hh : 0 ≤ factor a p δ := by unfold factor; positivity
  have hc := aggregate (F := hit f w) hf hu.unit hv.unit hq.toCuts hp.toCuts
    (fun i y => by rw [abs_of_nonneg (hit_nn _ _ _ _)]; exact hit_le _ _ _ _)
    (g := fun i x => factor a p δ * mean (fee f w v P i x) + 2*(4*a*p)*PairLaw.tiny n)
    (fun i x => add_nonneg (mul_nonneg hh (nn_of (fee_nn _ _ _ _ _ _))) (by positivity))
    (fun _ hi _ hx => sparse_cell hf hu hv hq hp.toCuts hi hx)
  simp only [plus,times,PairLaw.const] at hc
  exact hc.trans (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (fee_sum hp hf hv) hh) _) _)

end LogRank.PairEstimate
