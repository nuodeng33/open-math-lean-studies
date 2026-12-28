module

public import LogRank.SquareSlotMass

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d n : ℕ} {f q v : Key Z d → ℝ}
    {H P : Op Z d} {t ε : ℝ}

theorem read_cost {H : Op Z d} (hh : Moment.Contractive H) (q : Key Z d → ℝ)
    (hn : n ≤ d) : en (read H q n) ≤ cutFee d * en q :=
  (read_bound hh q n).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hn) (en_nn _))

theorem read_error (hh : Moment.Contractive H) (g q : Key Z d → ℝ)
    (hn : n ≤ d) : en (read H g n - read H q n) ≤ cutFee d * en (q-g) := by
  have he : read H g n - read H q n = -read H (q-g) n := by
    ext y
    simp [read,sub_dotProduct]
  rw [he,show en (-read H (q-g) n) = en (read H (q-g) n) by simp [en]]
  exact read_cost hh _ hn

theorem Probe.perturbation (h : Probe v t H) (hf : en f ≤ 1) (hn : n ≤ d)
    (hp : Moment.Contractive P) (hr : Cost (hankel v - P * hankel v) (ε^2)) :
    en (read H (concat f f) n - read (P*H) (concat f f) n) ≤
      4^d * (d+2) * cutFee d * (ε^2*t^2) := by
  have hi : Moment.Contractive (1 : Op Z d) := by intro x; simp [Moment.test]
  have hc := read_cost hi (concat f f) hn
  have hm : en (concat f f) ≤ (d:ℝ)+2 :=
    ((concat_cost f f).trans (mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_right (en_nn f) hf).trans hf))).trans (by linarith)
  have hu := hc.trans (mul_le_mul_of_nonneg_left hm (zero_le_one.trans (cutFee_ge d)))
  have hg := h.projected_cost hr
  have hb := read_sensitivity h.short (projected_short hp h.short)
    (by positivity) hg (concat f f) n
  exact hb.trans ((mul_le_mul (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hn) (by positivity)) hu (en_nn _)
    (by positivity)).trans_eq (by ring))

theorem Probe.measured (h : Probe v t H) (ht : 1 ≤ t) (hv : en v ≤ 1)
    (hn : n ≤ d) (hp : Moment.Contractive P) (g : Key Z d → ℝ)
    (hq : en (q-g) ≤ ε^2) (hs : en (read (P*H) q n) ≤ ε^2*(1+Angle.mass (P*H))) :
    en (read (P*H) g n) ≤ 4 * ((d:ℝ)+2) * cutFee d * (ε^2*t^2) := by
  have hz := projected_short hp h.short
  have ha : en (read (P*H) g n - read (P*H) q n) ≤ cutFee d * ε^2 :=
    (read_error hz g q hn).trans (mul_le_mul_of_nonneg_left hq
      (zero_le_one.trans (cutFee_ge d)))
  have ht' := one_le_pow₀ (n := 2) ht
  have hh : 1 + Angle.mass (P*H) ≤ t^2*((d:ℝ)+2) := by
    have hm := (hp.mass H).trans (h.mass hv)
    linarith
  have hb := hs.trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  have hc : 0 ≤ cutFee d := zero_le_one.trans (cutFee_ge _)
  have h₁ : cutFee d * ε^2 ≤ ((d:ℝ)+2)*cutFee d*(ε^2*t^2) := by
    have hj := le_mul_of_one_le_right (mul_nonneg hc (sq_nonneg ε)) ht'
    apply hj.trans
    rw [mul_assoc,mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have h₂ : ε^2 * (t^2 * ((d:ℝ)+2)) ≤ ((d:ℝ)+2)*cutFee d*(ε^2*t^2) := by
    exact (le_mul_of_one_le_right (by positivity) (cutFee_ge d)).trans_eq (by ring)
  let x := read (P*H) g n
  let y := read (P*H) q n
  have hx : en x ≤ 2 * (en (x-y)+en y) := by simpa using en_add (x-y) y
  apply hx.trans
  exact (mul_le_mul_of_nonneg_left (add_le_add (ha.trans h₁) (hb.trans h₂))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end LogRank.Square
