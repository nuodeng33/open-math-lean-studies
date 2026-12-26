module

public import RankCompetition.NR01.TransferRuns
public import RankCompetition.NR01.TransferOrbit

/-! An alternating sign pattern at four points of the circle
forces a first harmonic with constant term to vanish everywhere. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Gon

variable {n : ℕ}

def AffineWave (f : Fin n → ℝ) :=
  ∃ a b c : ℝ, ∀ i, f i = a + b*cos (ray i) + c*sin (ray i)

lemma wave_columns {f : Fin n → ℝ} (hf : f ∈ Gon.hull n) (hn : 3 ≤ n) : AffineWave f := by
  let _ : NeZero n := ⟨by omega⟩
  let x := (point n f).re
  let y := (point n f).im
  refine ⟨cos (theta n) * mass n f,-cos (theta n)*x + sin (theta n)*y,
    sin (theta n)*x + cos (theta n)*y,?_⟩
  intro i
  rw [coordinates hn hf,axis,cos_add,sin_add]
  unfold x y
  ring

def orient (x y z : Fin n) :=
  cos (ray x)*(sin (ray y)-sin (ray z)) +
  cos (ray y)*(sin (ray z)-sin (ray x)) +
  cos (ray z)*(sin (ray x)-sin (ray y))

lemma orient_eq (x y z : Fin n) :
    turn x y z = 2 * cos (theta n) * sin (theta n) * orient x y z := by
  rw [turn,(incident_angles x y).1,(incident_angles x y).2,(incident_angles x z).1,
    (incident_angles x z).2]
  simp only [cos_add,cos_sub,sin_sub,orient]
  linear_combination 2*cos (theta n)*sin (theta n) *
    (sin (ray z)*cos (ray y)-sin (ray y)*cos (ray z))*Real.cos_sq_add_sin_sq (ray x)

lemma orient_pos (hn : 3 ≤ n) {x y z : Fin n} (h₁ : x < y) (h₂ : y < z) :
    0 < orient x y z := by
  have ht := Around.turn_pos (x := x) (y := y) (z := z) (Or.inl ⟨h₁,h₂⟩) hn
  rw [orient_eq] at ht
  exact pos_of_mul_pos_right ht
    (mul_nonneg (mul_nonneg zero_le_two (Gon.cos_pos hn).le) (Gon.sin_pos hn).le)

lemma AffineWave.expand {f : Fin n → ℝ} (h : AffineWave f) (x y z w : Fin n) :
    orient y z w * f x - orient x z w * f y +
      orient x y w * f z - orient x y z * f w = 0 := by
  obtain ⟨a,b,c,he⟩ := h
  rw [he,he,he,he]
  unfold orient
  ring

lemma AffineWave.no_alternate (hn : 3 ≤ n) {f : Fin n → ℝ} (h : AffineWave f)
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : f a ≤ 0) (hb : 0 ≤ f b) (hc : f c ≤ 0) (hd : 0 ≤ f d) :
    ∀ x, f x = 0 := by
  have h₁ := orient_pos hn hbc hcd
  have h₂ := orient_pos hn (hab.trans hbc) hcd
  have h₃ := orient_pos hn hab (hbc.trans hcd)
  have h₄ := orient_pos hn hab hbc
  have he := h.expand a b c d
  have ht := mul_nonpos_of_nonneg_of_nonpos h₁.le ha
  have hu := mul_nonneg h₂.le hb
  have hv := mul_nonpos_of_nonneg_of_nonpos h₃.le hc
  have hw := mul_nonneg h₄.le hd
  have ha' : f a = 0 :=
    (mul_eq_zero.mp (show orient b c d * f a = 0 by linarith)).resolve_left h₁.ne'
  have hb' : f b = 0 :=
    (mul_eq_zero.mp (show orient a c d * f b = 0 by linarith)).resolve_left h₂.ne'
  have hc' : f c = 0 :=
    (mul_eq_zero.mp (show orient a b d * f c = 0 by linarith)).resolve_left h₃.ne'
  intro x
  have hz := h.expand a b c x
  rw [ha',hb',hc',mul_zero,mul_zero,mul_zero,sub_zero,add_zero,zero_sub,neg_eq_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left h₄.ne'

lemma nonalternating_functions (hn : 3 ≤ n) {W : Finset (Fin n)}
    {f : Fin n → Fin n → ℝ}
    (hp : ∀ i ∈ W, ∀ j, 0 ≤ f i j) (hz : ∀ i ∈ W, f i i = 0)
    (hw : ∀ i ∈ W, ∀ j ∈ W, AffineWave (f i - f j)) :
    Runs.Nonalternating W f := by
  intro a ha b hb c hc d hd hab hbc hcd he hf
  have h₁ : (f a-f b) a ≤ 0 := by rw [Pi.sub_apply,hz a ha];linarith [hp b hb a]
  have h₂ : 0 ≤ (f a-f b) b := by rw [Pi.sub_apply,hz b hb,sub_zero];exact hp a ha b
  have h₃ : (f a-f b) c ≤ 0 := by rw [Pi.sub_apply,he,hz c hc];linarith [hp b hb c]
  have h₄ : 0 ≤ (f a-f b) d := by rw [Pi.sub_apply,hf,hz d hd,sub_zero];exact hp a ha d
  exact sub_eq_zero.mp (funext ((hw a ha b hb).no_alternate hn hab hbc hcd h₁ h₂ h₃ h₄))

end RankCompetition.NR01.Transfer
