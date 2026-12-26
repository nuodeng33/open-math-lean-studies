module

public import TR03.DualPad
public import TR03.DualClosure
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Selection of a common weighted set for two real decompositions of the
identity. We use a double barrier as in the deterministic sparsification
argument of Boutsidis, Drineas and Magdon-Ismail (2011). -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Dual
open Matrix Finset
variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] {A : Sq ι} {B : Sq κ}

variable {r n : ℕ}

theorem down (hr : 0 < r) (hn : 2*r ≤ Fintype.card ν)
    {l : Fin (2*r) → ℝ} (hl : Positive l) (e : Fin (2*r) ↪ ν) {c : ℝ}
    (h : ∀ t : ℝ, 0 < t → c ≤ x r (fun i => pad e l i+t)) :
    c ≤ 193 * x r l := by
  have hk : r ≤ Fintype.card ν := by omega
  obtain ⟨V,hv⟩ := large_zero (pad e l) hk (pad_nn e hl) h
  obtain ⟨U,hu,he⟩ := expand e hl V
  obtain ⟨I,T,hT⟩ := compress hl hr hk U hu
  have hc := hv I T
  dsimp only at hc
  rw [he] at hc
  rw [en_rows,transpose_mul,transpose_transpose] at hT
  simp only [Matrix.mul_assoc] at hc hT
  exact hc.trans hT

theorem extend (hr : 0 < r) (hn : 2*r ≤ n) {l : Fin (2*r) → ℝ} (hl : Positive l)
    {c : ℝ} (hc : 193 < c) :
    ∃ w : Fin n → ℝ, Positive w ∧ y r l ≤ y r w ∧ x r w < c*x r l := by
  have hk : r < Fintype.card (Fin (2*r)) := by rw [Fintype.card_fin]; omega
  have hn' : 2*r ≤ Fintype.card (Fin n) := by simpa using hn
  let e : Fin (2*r) ↪ Fin n := Fin.castLEEmb hn
  by_contra hf
  have ht (t : ℝ) (ht : 0 < t) : c*x r l ≤ x r (fun i => pad e l i+t) := by
    obtain ⟨hp,hy⟩ := expand_y e hl hk.le ht
    exact le_of_not_gt fun h => hf ⟨_,hp,hy,h⟩
  exact (not_lt_of_ge (down hr hn' hl e ht)) (mul_lt_mul_of_pos_right hc (x_pos hl hk))

end TR03.Dual

namespace TR03
open Finset
variable {r n : ℕ}

theorem reverse_covariance_spectrum (hr : 0 < r) (hn : 2*r ≤ n)
    {l : Fin (2*r) → ℝ} (hl : Positive l) {c : ℝ} (hc : 193 < c) :
    ∃ w : Fin n → ℝ, Positive w ∧ y r l / x r l ≤ c * (y r w / x r w) := by
  obtain ⟨w,hw,hy,hx⟩ := Dual.extend hr hn hl hc
  have hk : r < Fintype.card (Fin (2*r)) := by rw [Fintype.card_fin]; omega
  have hk' : r < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  refine ⟨w,hw,?_⟩
  rw [← mul_div_assoc,div_le_div_iff₀ (x_pos hl hk) (x_pos hw hk')]
  calc
    _ ≤ y r w * x r w := mul_le_mul_of_nonneg_right hy (x_pos hw hk').le
    _ ≤ y r w * (c*x r l) := mul_le_mul_of_nonneg_left hx.le (y_pos hw hk').le
    _ = _ := by ring

theorem reverse_covariance (hr : 0 < r) (hn : 2*r ≤ n) :
    R (2*r) r ≤ 193 * R n r := by
  have hn' : r < n := by omega
  have h : ∀ c : ℝ, 193 < c → R (2*r) r ≤ c * R n r := by
    intro c hc
    have hp : Positive (fun _ : Fin (2*r) => (1:ℝ)) := fun _ => one_pos
    refine csSup_le ⟨_,_,hp,rfl⟩ ?_
    rintro _ ⟨l,hl,rfl⟩
    obtain ⟨w,hw,he⟩ := reverse_covariance_spectrum hr hn hl hc
    exact he.trans (mul_le_mul_of_nonneg_left (ratio_le_R hn' hw) (by linarith))
  have hv : Set.Ioi (193:ℝ) ⊆ {c : ℝ | R (2*r) r ≤ c * R n r} := fun c hc => h c hc
  exact closure_minimal hv (isClosed_le continuous_const (continuous_id.mul continuous_const))
    (show (193:ℝ) ∈ closure (Set.Ioi 193) by rw [closure_Ioi]; exact le_rfl)

end TR03
