module

public import RA18.MixtureGame
public import RA18.MixturePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Sparse common laws on an arbitrary table of adversarial directions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Mixture
open Matrix Finset Decoder
open scoped Classical
variable {n r : ℕ} {V : Frame n r} {w : Fin n → ℝ}


structure Table (n r : ℕ) where
  f : Choice n r → Fin n → ℝ
  supp : ∀ J i, i ∉ J.val → f J i = 0
  nz : ∀ J, f J ≠ 0

def energy (V : Frame n r) (F : Table n r) (J : Choice n r) :=
  sq (Vᵀ *ᵥ F.f J)

def loss (V : Frame n r) (F : Table n r) : Matrix (Choice n r) (Fin n) ℝ :=
  Matrix.of fun J i => F.f J i ^ 2 - energy V F J

theorem read_loss (F : Table n r) (J : Choice n r) (h : (∑ i, w i) = 1) :
    (loss V F *ᵥ w) J = (∑ i, w i * F.f J i ^ 2) - energy V F J := by
  simp only [loss,mulVec,dotProduct,of_apply,sub_mul,sum_sub_distrib,← mul_sum,h,mul_one]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem sharp_paid (h : Sharp V) (F : Table n r) : Paid (loss V F) := by
  intro w hp ht
  obtain ⟨J,hJ⟩ := h w hp ht.le
  refine ⟨J,?_⟩
  rw [read_loss F J ht]
  exact sub_nonpos.mpr (hJ (F.f J) (F.supp J))

theorem sharp_of_paid [NeZero n] (h : ∀ F : Table n r, Paid (loss V F)) : Sharp V := by
  intro w hp ht
  by_contra! hh
  have hn (J : Choice n r) :
      ∃ x : Fin n → ℝ, (∀ i ∉ J.val, x i = 0) ∧ sq (Vᵀ *ᵥ x) < ∑ i, w i * x i ^ 2 := by
    by_contra! hz
    exact hh J (fun x hx => hz x hx)
  choose f hf he using hn
  have hnz (J) : f J ≠ 0 := by
    intro h0
    have hb := he J
    simp [h0,sq] at hb
  let F : Table n r := ⟨f,hf,hnz⟩
  have hs := sum_pos (s := univ) (fun i _ => hp i) univ_nonempty
  let d (i) := (∑ j, w j)⁻¹ * w i
  have hd (i) : w i ≤ d i := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      ((one_le_inv₀ hs).mpr ht) (hp i).le
  have hd1 : (∑ i, d i) = 1 := by rw [show (∑ i, d i) =
    (∑ j, w j)⁻¹ * ∑ i, w i from (mul_sum _ _ _).symm,inv_mul_cancel₀ hs.ne']
  obtain ⟨J,hJ⟩ := h F d (fun i => (hp i).trans_le (hd i)) hd1
  rw [read_loss F J hd1] at hJ
  exact (he J).not_ge ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i)
    (sq_nonneg (f J i))).trans (sub_nonpos.mp hJ))

/-- One law controls all the diagonals. The normalization fixes its total
energy under the frame, not its total mass. -/
def Short (V : Frame n r) (F : Table n r) : Prop :=
  ∃ (T : Finset (Choice n r)) (p : Choice n r → ℝ),
    T.card ≤ n ∧ (∀ J ∈ T, 0 < p J) ∧
    (∑ J ∈ T, p J * energy V F J) = 1 ∧ ∀ i, ∑ J ∈ T, p J * F.f J i ^ 2 ≤ 1

theorem short_of_paid [NeZero n] {F : Table n r} (h : Paid (loss V F)) : Short V F := by
  obtain ⟨T,p,hT,hc,hp,hi⟩ := thin _ h
  let c := ∑ J ∈ T, p J * energy V F J
  have hb (i) : ∑ J ∈ T, p J * F.f J i ^ 2 ≤ c := by
    have hu := hi i
    simp only [loss,of_apply,mul_sub,sum_sub_distrib] at hu
    exact sub_nonpos.mp hu
  have hpos : 0 < c := by
    obtain ⟨J,hJ⟩ := hT
    obtain ⟨i,hi⟩ : ∃ i, F.f J i ≠ 0 := by
      by_contra! hn
      exact F.nz J (funext hn)
    exact (sum_pos' (fun K hK => mul_nonneg (hp K hK).le (sq_nonneg (F.f K i)))
      ⟨J,hJ,mul_pos (hp J hJ) (sq_pos_of_ne_zero hi)⟩).trans_le (hb i)
  refine ⟨T,fun J => c⁻¹ * p J,by simpa using hc,
    fun J hJ => mul_pos (inv_pos.mpr hpos) (hp J hJ),?_,fun i => ?_⟩
  · simp only [mul_assoc,← mul_sum]
    exact inv_mul_cancel₀ hpos.ne'
  simp only [mul_assoc,← mul_sum]
  exact (inv_mul_le_iff₀ hpos).mpr (by rw [mul_one]; exact hb i)

theorem short [NeZero n] (h : Sharp V) (F : Table n r) : Short V F :=
  short_of_paid (sharp_paid h F)

theorem Short.paid {F : Table n r} (h : Short V F) : Paid (loss V F) := by
  obtain ⟨T,p,_,hp,he,hb⟩ := h
  intro d hd h1
  by_contra! ha
  have ht : T.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem,sum_empty] at he
    exact zero_ne_one he
  have hu : 0 < ∑ J ∈ T, p J * (loss V F *ᵥ d) J :=
    sum_pos (fun J hJ => mul_pos (hp J hJ) (ha J)) ht
  simp only [read_loss F _ h1,mul_sub,sum_sub_distrib,he,mul_sum] at hu
  rw [sum_comm] at hu
  apply (sub_pos.mp hu).not_ge
  conv_rhs => rw [← h1]
  refine sum_le_sum fun i _ => ?_
  have hi := mul_le_mul_of_nonneg_left (hb i) (hd i).le
  rw [mul_one,mul_sum] at hi
  exact le_trans (sum_le_sum (fun J _ => (mul_left_comm _ _ _).le)) hi

end RA18.Weight.Mixture
