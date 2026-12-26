module

public import RankCompetition.NR01.TransferOddTriples

/-! Combining the two cubic evaluations determines the square
of the sum of the three angular cosines. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real

namespace RankCompetition.NR01.Transfer.OddPower.Triple

variable {P Q : Triple} {c : ℝ} {n : ℕ}

def plus (p : Triple) (c : ℝ) :=
  quadratic c p.a * quadratic c p.b * quadratic c p.d

def minus (p : Triple) (c : ℝ) :=
  quadratic c (-p.a) * quadratic c (-p.b) * quadratic c (-p.d)

lemma made.cube_left (hp : made n P) (hc : EntryCos n c) (hn : 0 < n) :
    Rel n 3 (P.atLeft c) (P.atLeft c * P.plus c) := by
  have h := hc.cube hn
  have he := ((h.sub (hp.1.cube hn)).mul (h.sub (hp.2.1.cube hn))).mul (h.sub (hp.2.2.cube hn))
  rw [cube_difference,cube_difference,cube_difference] at he
  convert he using 1
  · rfl
  unfold atLeft plus
  ring

lemma made.cube_right (hp : made n P) (hc : EntryCos n c) (hn : 0 < n) :
    Rel n 3 (P.atRight c) (P.atRight c * P.minus c) := by
  have h := hc.cube hn
  have he := ((h.add (hp.1.cube hn)).mul (h.add (hp.2.1.cube hn))).mul (h.add (hp.2.2.cube hn))
  rw [cube_sum,cube_sum,cube_sum] at he
  convert he using 1
  · rfl
  unfold atRight minus
  ring

def remainder (c b : ℝ) :=
  let h := 4*c^2 - 3
  16*h*b^2 + (-8*h^2+16*c^2*h)*b + h^3

lemma combined (p : Triple) (c : ℝ) :
    p.plus c + p.minus c =
      2*(64*(p.mix c)^2 + 48*(1-2*c^2)*p.norm - 12*p.A^2 + remainder c p.B) := by
  unfold plus minus quadratic mix norm remainder A D B
  ring

theorem sum_squared (hn : Odd n) (h₃ : Nat.Coprime 3 n) (hc : EntryCos n c) (hc' : c ≠ 0)
    (hp : made n P) (hq : made n Q) (hl : P.atLeft c = Q.atLeft c)
    (hr : P.atRight c = Q.atRight c) (hne : P.atLeft c ≠ 0) :
    P.A ^ 2 = Q.A ^ 2 := by
  have he := (hp.cube_left hc hn.pos).transfer (hq.cube_left hc hn.pos) hn.pos h₃ hl
  have hf := (hp.cube_right hc hn.pos).transfer (hq.cube_right hc hn.pos) hn.pos h₃ hr
  rw [← hl] at he
  rw [← hr] at hf
  have ha := mul_left_cancel₀ hne he
  have hb := mul_left_cancel₀ (hp.right_ne hc hn) hf
  have hh := congrArg₂ (· + ·) ha hb
  obtain ⟨hs,ht⟩ := coefficients hc' hl hr
  rw [combined,combined,hs,ht,equal_norm hn hp hq hs] at hh
  linarith only [hh]

end RankCompetition.NR01.Transfer.OddPower.Triple
