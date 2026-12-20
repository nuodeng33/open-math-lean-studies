module
public import CoolResidual
@[expose] public section

/-! Strict probe contraction with signed slack on every high-logit step.
Only a uniform residual cutoff is needed; no gradient limit is assumed. -/
open Real Filter Topology
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ} {r q : Row}
variable {z μ ω : ℝ} {a : Datum L}

theorem read_delta :
    (update L ε η S j).1 - (S j).1 = η * rd ε S j L := by
  simp only [update,rd,add_sub_cancel_left]

theorem gate_delta :
    w L (update L ε η S j) - w L (S j) = η * (S j).1 * pr ε S j L := by
  rw [w,w,full_gate,add_sub_cancel_left]
  rfl

theorem positive_drive (v : Rate L ε η ω μ z a) (ch : Chilled ε ω z a S)
    (u : Hot L 1 (S j)) (hn : near L (S j)) :
    rd ε S j L ≤ 0 ∧ pr ε S j L ≤ -(ω/2) := by
  have hb := bpos L
  have hm := v.wp
  have hz := v.zp
  have ht := u.pos
  have hc := u.anchored v.toRegime hn (Or.inr v.anch)
  have he : T 1 (S j) / 16 ≤ B L * g (S j).2 a := by
    have hl : T 1 (S j) / 16 ≤ max (w L (S j)) 0 + T 1 (S j) / 16 :=
      le_add_of_nonneg_left (le_max_right _ _)
    have hh : (1 / B L) * (T 1 (S j)/16) ≤ g (S j).2 a :=
      (mul_le_mul (coeff_bounds v.toRegime a).1 hl (by positivity)
        (coeff_pos v.toRegime a).le).trans hc
    rw [one_div,inv_mul_eq_div] at hh
    linarith only [(div_le_iff₀ hb).mp hh]
  have hg : a ∈ live L (S j).2 :=
    mem_live.mpr (pos_of_mul_pos_right ((show 0 < T 1 (S j)/16 by positivity).trans_le he) hb.le)
  have ⟨hr,hp⟩ := (ch.gradient v u).2.2 hg
  constructor
  · apply nonpos_of_mul_nonpos_right _ hb
    linarith only [mul_le_mul_of_nonneg_left hr hb.le,
      mul_le_mul_of_nonneg_left he hm.le,
      mul_le_mul_of_nonneg_left u.cap (show 0 ≤ (B L)^2 * z by positivity),
      mul_le_mul_of_nonneg_left v.zc ht.le,mul_pos hm ht]
  · have hl : (B L)^2 ≤ (B L)^3 :=
      pow_le_pow_right₀ (by linarith only [b_min v.toRegime]) (by decide)
    linarith only [hp,v.zc,mul_le_mul_of_nonneg_left hl hz.le,hm]

theorem positive_fall (v : Rate L ε η ω μ z a) (ch : Chilled ε ω z a S)
    (u : Hot L 1 (S j)) (hn : near L (S j)) :
    w L (update L ε η S j) ≤ w L (S j) - η*(S j).1*(ω/2) := by
  have ha : 0 < (S j).1 := by simpa [A] using u.read
  linarith only [gate_delta (η:=η) (ε:=ε) (L:=L) (S:=S) (j:=j),
    mul_le_mul_of_nonneg_left (positive_drive v ch u hn).2 (mul_nonneg v.pos.le ha.le)]

theorem positive_hit (v : Rate L ε η ω μ z a) (ch : Chilled ε ω z a S)
    (u : Hot L 1 (S j)) : Q L (update L ε η S j) ≤ (1-μ)*Q L (S j) := by
  let r := update L ε η S j
  have ma := motion v.toValid u.sign u.read
  have ha : 0 < (S j).1 := by simpa [A] using u.read
  change r.1 * max (w L r) 0 ≤ (1-μ) * ((S j).1 * max (w L (S j)) 0)
  by_cases hn : near L (S j)
  · have hf := positive_fall v ch u hn
    have hw : max (w L (S j)) 0 ≤ 2*B L*(S j).1 := by simpa [A] using u.wbound v.toRegime
    have hh := mul_le_mul_of_nonneg_left hw v.mp.le
    have hs : max (w L r) 0 ≤ (1-μ)*max (w L (S j)) 0 := by
      apply max_le _ (mul_nonneg (sub_nonneg.mpr v.ml) (le_max_right _ _))
      unfold r
      linarith only [hh,hf,le_max_left (w L (S j)) 0,mul_le_mul_of_nonneg_right v.mh ha.le]
    have hr : r.1 ≤ (S j).1 := by
      unfold r
      linarith only [read_delta (L:=L) (η:=η) (ε:=ε) (S:=S) (j:=j),
        mul_nonpos_of_nonneg_of_nonpos v.pos.le (positive_drive v ch u hn).1]
    linarith only [mul_le_mul_of_nonneg_right hr (le_max_right (w L r) 0),
      mul_le_mul_of_nonneg_left hs ha.le]
  · have hh := u.far v.toRegime ma hn
    unfold r
    rw [hh.1,hh.2.1]
    norm_num

theorem negative_hit (v : Rate L ε η ω μ z a) (ch : Chilled ε ω z a S)
    (u : Ready L (-1) (S j)) :
    Q L (update L ε η S j) ≤ (1-μ)*Q L (S j) - μ/16 * (A (-1) (S j)*T (-1) (S j)) := by
  let r := update L ε η S j
  let a₀ := A (-1) (S j)
  let a₁ := A (-1) r
  let w₀ := w L (S j)
  let w₁ := w L r
  have hp := v.pos
  have hb := bpos L
  have hz := v.zp
  have ha : 0 < a₀ := u.read
  have hw : T (-1) (S j)/8 ≤ w₀ := u.deep rfl
  have hw' : 0 ≤ w₀ := by linarith only [hw,u.pos]
  have hc : w₀ ≤ 2*B L*a₀ := (le_max_left _ _).trans (u.toHot.wbound v.toRegime)
  have ⟨hr,hs,_⟩ := ch.gradient v u.toHot
  have ma := motion v.toValid u.sign u.read
  have ⟨_,ha',ha''⟩ := u.toHot.read_change v.toRegime ma
  have ha1 : 0 < a₁ := ha'
  have ha2 : a₁ ≤ 2*a₀ := ha''
  have ha3 : a₀-a₁ ≤ 2*η*B L*a₀*z := by
    unfold a₀ a₁ r
    unfold A at *
    linarith only [mul_le_mul_of_nonneg_left hr hp.le,
      read_delta (L:=L) (η:=η) (ε:=ε) (S:=S) (j:=j)]
  have hw3 : w₀-w₁ ≤ η*a₀*(B L)^2*z := by
    have hh := mul_le_mul_of_nonneg_left hs (mul_nonneg hp.le ha.le)
    unfold a₀ A at hh
    unfold w₀ w₁ a₀ r A
    linarith only [hh,gate_delta (L:=L) (η:=η) (ε:=ε) (S:=S) (j:=j)]
  have hm : a₀*w₀-a₁*w₁ ≤ μ/16 * (a₀*T (-1) (S j)) := by
    have h1 := mul_le_mul ha3 hc hw' (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hw3 ha1.le
    have h3 := mul_le_mul_of_nonneg_right ha2 (show 0 ≤ η*a₀*(B L)^2*z by positivity)
    have h4 : a₀ ≤ 2 * B L * T (-1) (S j) := u.cap
    have ht := u.pos
    linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left h4
      (show 0 ≤ η * B L ^ 2 * a₀ * z by positivity),mul_le_mul_of_nonneg_right v.cube
      (show 0 ≤ z*a₀*T (-1) (S j) by positivity),
      mul_le_mul_of_nonneg_right v.zm (show 0 ≤ a₀*T (-1) (S j) by positivity),
      show 0 ≤ z*a₀*T (-1) (S j) by positivity]
  have he (q : Row) : Q L q = -(A (-1) q * max (w L q) 0) := by unfold Q A w P;ring
  rw [he,he]
  change -(a₁ * max w₁ 0) ≤ (1-μ)*(-(a₀ * max w₀ 0)) - μ/16*(a₀*T (-1) (S j))
  rw [max_eq_left hw']
  linarith only [hm,mul_le_mul_of_nonneg_left (le_max_left w₁ 0) ha1.le,
    mul_le_mul_of_nonneg_left hw (mul_nonneg v.mp.le ha.le)]

theorem signed_hit (v : Rate L ε η ω μ z a) (ch : Chilled ε ω z a S)
    (u : Ready L s (S j)) :
    Q L (update L ε η S j) ≤ (1-μ)*Q L (S j) - μ/16 * Dn s (S j) := by
  rcases signs u.sign with rfl | rfl
  · simpa [Dn,show (1:ℝ) ≠ -1 by norm_num] using positive_hit v ch u.toHot
  · simpa [Dn] using negative_hit v ch u

#print axioms signed_hit

end MAIS.CoinLine.Mixed.Geometry
