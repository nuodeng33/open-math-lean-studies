module

public import RankCompetition.NR01.TransferOddValues

/-! Elementary symmetric expressions of three entries.
The two conjugate products determine the quadratic coefficient
and a linear combination of the other two coefficients. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real

namespace RankCompetition.NR01.Transfer.OddPower

structure Triple where
  a : ℝ
  b : ℝ
  d : ℝ

namespace Triple

variable {P Q : Triple} {c : ℝ} {n : ℕ}

def A (p : Triple) := p.a+p.b+p.d
def B (p : Triple) := p.a*p.b+p.a*p.d+p.b*p.d
def D (p : Triple) := p.a*p.b*p.d
def atLeft (p : Triple) (x : ℝ) := (x-p.a)*(x-p.b)*(x-p.d)
def atRight (p : Triple) (x : ℝ) := (x+p.a)*(x+p.b)*(x+p.d)
def mix (p : Triple) (x : ℝ) := p.D + x^2*p.A
def norm (p : Triple) := p.A^2 + 2*p.A*p.D
def liftB (p : Triple) :=
  doubled p.a * doubled p.b + doubled p.a * doubled p.d + doubled p.b * doubled p.d
def made (n : ℕ) (p : Triple) := EntryCos n p.a ∧ EntryCos n p.b ∧ EntryCos n p.d

lemma left_eq (p : Triple) (x : ℝ) :
    p.atLeft x = x^3 + x*p.B - p.mix x := by
  unfold atLeft mix A B D
  ring

lemma right_eq (p : Triple) (x : ℝ) :
    p.atRight x = x^3 + x*p.B + p.mix x := by
  unfold atRight mix A B D
  ring

lemma coefficients (hc : c ≠ 0) (hl : P.atLeft c = Q.atLeft c)
    (hr : P.atRight c = Q.atRight c) : P.B = Q.B ∧ P.mix c = Q.mix c := by
  rw [left_eq,left_eq] at hl
  rw [right_eq,right_eq] at hr
  constructor
  · apply mul_left_cancel₀ hc
    linarith
  linarith

lemma lift_eq (p : Triple) :
    p.liftB = 3 + 8*p.B + 4*p.B^2 - 4*p.norm := by
  unfold liftB doubled norm A B D
  ring

lemma made.double (h : made n P) (hn : 0 < n) : Rel n 2 P.B P.liftB := by
  obtain ⟨ha,hb,hd⟩ := h
  have h₁ := ha.square hn
  have h₂ := hb.square hn
  have h₃ := hd.square hn
  exact ((h₁.mul h₂).add (h₁.mul h₃)).add (h₂.mul h₃)

lemma equal_norm (hn : Odd n) (hp : made n P) (hq : made n Q)
    (hb : P.B = Q.B) : P.norm = Q.norm := by
  have he := (hp.double hn.pos).transfer (hq.double hn.pos) hn.pos (Nat.coprime_two_left.mpr hn) hb
  rw [lift_eq,lift_eq,hb] at he
  linarith

lemma made.right_ne (hp : made n P) (hc : EntryCos n c) (hn : Odd n) :
    P.atRight c ≠ 0 :=
  mul_ne_zero (mul_ne_zero
    (fun he => hc.not_opposite hp.1 hn (eq_neg_of_add_eq_zero_left he))
    (fun he => hc.not_opposite hp.2.1 hn (eq_neg_of_add_eq_zero_left he)))
    (fun he => hc.not_opposite hp.2.2 hn (eq_neg_of_add_eq_zero_left he))

end Triple
end RankCompetition.NR01.Transfer.OddPower
