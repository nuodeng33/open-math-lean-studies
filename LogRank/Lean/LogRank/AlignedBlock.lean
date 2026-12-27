module

public import LogRank.TransferRatio

/-! One retained submatrix with a single witness for every margin
score, regardless of the overshoot or of the number of product terms. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a w : I → ℝ} {c z : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

open Correlation
variable {K n : ℕ} {e : ℝ}

structure Aligned (f : X → Y → Bool) (b : Bool) (p : X → ℝ) (q : Y → ℝ) (L : ℕ) : Prop where
  left : Law p
  right : Law q
  rows : ∀ i, 0 < p i
  cols : ∀ j, 0 < q j
  pos : 0 < interaction (bad f b) p q
  bound : Restrained f b p q L
  score : ∀ S, Margin f b S →
    interaction (bad f b) p q ≤ expectation (S * residual (bad f b) p q) p q

theorem aligned_block (hh : Calibrated f b K n e)
    (hd : 1024*(height (bitMatrix f).rank+15) ≤ Correlation.exponent K n)
    (hl : 256*L ≤ Correlation.exponent K n) :
    ∃ (U : Finset X) (V : Finset Y), U.Nonempty ∧ V.Nonempty ∧
      ∃ a c, Aligned (block f U V) b a c L := by
  have hg : 512 ≤ Correlation.exponent K n := by omega
  obtain ⟨p,q,hc⟩ := quiet hh (by omega)
  have ht := hc.floor hg
  have hx := hc.best.squared_likelihood hh
  have hs : Opt (gain (Function.swap f) b e (Correlation.exponent K n)) q p := hc.best.swap
  have hy := hs.squared_likelihood hh.swap
  obtain ⟨U,hu,a,tx,ha⟩ := choose_core p hc.best.left hc.rows hx ht hc.pos hc.half
  obtain ⟨V,hv,c,ty,hb⟩ := choose_core q hc.best.right hc.cols hy ht hc.pos hc.half
  let _ := hu.to_subtype
  let _ := hv.to_subtype
  have hm : 1024*((height (bitMatrix f).rank:ℝ)+12+3) ≤ (Correlation.exponent K n:ℝ) := by
    rw [add_assoc]
    norm_num
    exact_mod_cast hd
  have hr := hc.regular tx ty ha hb hm
  have he := hr.kept tx.small ty.small
  exact ⟨U,V,hu,hv,a,c,tx.small,ty.small,tx.source,ty.source,
    (by have hp := hc.pos; exact (by linarith : 0 < e/8).trans_le he),
    hc.restrict_ratio tx ty hr hl,fun _ h => hr.backed tx.small ty.small h⟩

theorem Aligned.rigidity (e : Aligned f b p q H) {S A : X → Y → ℝ}
    (hv : Margin f b S) {C : ℝ} (ha : Pays p q A C) (hc : C ≤ H) :
    ((H:ℝ)-C)^2 ≤ remainder (S - A) p q := by
  let Z := S-A
  let R := residual (bad f b) p q
  let s := interaction (bad f b) p q
  have hs : 0 < s := e.pos
  have h₀ : 0 ≤ s*((H:ℝ)-C) := mul_nonneg hs.le (sub_nonneg.mpr hc)
  have hm : s*((H:ℝ)-C) ≤ (H:ℝ)*expectation (Z*R) p q := by
    unfold Z R s
    rw [sub_mul,expect_sub]
    linarith only [e.bound.test e.left e.right e.rows e.cols e.pos ha,
      mul_le_mul_of_nonneg_left (e.score S hv) (Nat.cast_nonneg (α := ℝ) H)]
  have h₁ := (pow_le_pow_left₀ h₀ hm 2).trans
    (e.bound.proxy_bound e.left e.right e.rows e.cols e.pos Z)
  rw [mul_pow,mul_assoc] at h₁
  exact le_of_mul_le_mul_left h₁ (by positivity)

end LogRank.Signal
