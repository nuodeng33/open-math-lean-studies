module

public import LogRank.PairLawNeighbors

/-! Outside an exceptionally small set of row pairs, compare both the centered product and the uncentered intersection to the smaller color. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairLaw

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick
variable {a b c p δ ε t : ℝ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool} {w : Bool}
variable {S : Finset X} {T : Finset Y}

def centered (f : X → Y → Bool) (w : Bool) (p : ℝ) (i : X) (y : Y) :=
  hit f w i y - p

variable [Nonempty Y] {i x : X}

theorem Surface.around (u : Surface f w p δ n) (hi : i ∈ good f w p δ)
    (he : i ∉ exceptions f w p δ x) :
    |overlap f w i x - p*deg f w univ x| ≤ 2*δ*p := by
  have hl := mul_le_mul_of_nonneg_left (outside he).1 (prob_nn (near f w x))
  have hr := mul_le_mul_of_nonneg_left (outside he).2 (prob_nn (near f w x)ᶜ)
  rw [← overlap_eq,near_mass] at hl
  rw [← overlap_rest,compl,near_mass] at hr
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right u.tol.le (u.small.trans (by norm_num))) u.pos.le
  have hx : deg f w univ x ≤ 1 := avg_le univ_nonempty fun _ _ => hit_le _ _ _ _
  have hp := mul_nonneg (sq_nonneg δ) u.pos.le
  have h₁ := mul_le_mul_of_nonneg_left hx hp
  have h₂ := mul_nonneg hp (deg_nn f w univ x)
  rw [abs_le]
  constructor <;> linarith only [hl,hr,h₁,h₂,hh,(bounds hi).2,hp]

theorem Surface.meet (u : Surface f w p δ n) (hi : i ∈ good f w p δ)
    (hx : x ∈ good f w p δ) (he : i ∉ exceptions f w p δ x) :
    overlap f w i x ≤ 2*p^2+2*δ*p := by
  have h₀ := (abs_le.mp (u.around hi he)).2
  have h₁ := mul_le_mul_of_nonneg_left (bounds hx).2 u.pos.le
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_right u.small (sq_nonneg p),sq_nonneg p]

theorem Surface.correlation (u : Surface f w p δ n) (hi : i ∈ good f w p δ)
    (he : i ∉ exceptions f w p δ x) :
    |mean (fun y => centered f w p i y * centered f w p x y)| ≤ 3*δ*p := by
  have hh : mean (fun y => centered f w p i y * centered f w p x y) =
      (overlap f w i x - p*deg f w univ x) - p*(deg f w univ i-p) := by
    change _ = (mean (fun y => hit f w i y * hit f w x y) - p*mean (hit f w x)) -
      p*(mean (hit f w i)-p)
    rw [← times,← diff]
    have h₀ : mean (hit f w i)-p = mean (fun y => hit f w i y - p) := by rw [diff,const]
    rw [h₀,← times,← diff]
    exact eq_of fun _ => by unfold centered;ring
  rw [hh]
  have ha : |deg f w univ i-p| ≤ δ*p := (mem_filter.mp hi).2
  have hb := mul_le_mul_of_nonneg_left ha u.pos.le
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos u.pos]
  linarith only [u.around hi he,hb,
    mul_le_mul_of_nonneg_right u.half (mul_nonneg u.tol.le u.pos.le),
    mul_nonneg u.tol.le u.pos.le]

end LogRank.PairLaw
