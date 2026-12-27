module

public import RankCompetition.NR01.GaleOrth

/-!
Two alternating chords and a positive functional give coordinates. The zero test will make the restriction map injective.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Odd.Slice

variable {V W : Submodule ℝ E} {a b c d p q h z : E}

/-- A form taking strict opposite signs at two markers cannot be
shifted by a negative multiple of a positive form and be nonnegative
at both markers. -/
theorem two_signs {A B C D t u : ℝ} (ha : 0 < A) (hb : B < 0)
    (hc : 0 < C) (hd : 0 < D)
    (hx : 0 ≤ t*A + u*C) (hy : 0 ≤ t*B + u*D) :
    0 ≤ u ∧ (u = 0 → t = 0) := by
  constructor
  · by_contra! h
    rcases le_total 0 t with h'|h'
    · exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos h' hb.le)
        (mul_neg_of_neg_of_pos h hd)).not_ge hy
    exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg h' ha.le)
      (mul_neg_of_neg_of_pos h hc)).not_ge hx
  intro hu
  rw [hu,zero_mul,add_zero] at hx hy
  rcases lt_trichotomy t 0 with ht|ht|ht
  · exact False.elim ((mul_neg_of_neg_of_pos ht ha).not_ge hx)
  · exact ht
  exact False.elim ((mul_neg_of_pos_of_neg ht hb).not_ge hy)

variable (W : Submodule ℝ E) (p q h : E)

def combo : (Fin 3 → ℝ) →ₗ[ℝ] E :=
  (LinearMap.proj 0).smulRight p + (LinearMap.proj 1).smulRight q + (LinearMap.proj 2).smulRight h

theorem combo_apply (r : Fin 3 → ℝ) :
    combo p q h r = r 0 • p + r 1 • q + r 2 • h := rfl

theorem combo_dot (r : Fin 3 → ℝ) (x : E) :
    weight (combo p q h r) x =
    r 0 * weight p x + r 1 * weight q x + r 2 * weight h x := by
  rw [symmetry,combo_apply,map_add,map_add,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul,symmetry x]

structure Stripe (a b c d : E) : Prop where
  pa : weight p a = 0
  pb : weight p b < 0
  pc : weight p c = 0
  pd : 0 < weight p d
  qa : 0 < weight q a
  qb : weight q b = 0
  qc : weight q c < 0
  qd : weight q d = 0
  ha : 0 < weight h a
  hb : 0 < weight h b
  hc : 0 < weight h c
  hd : 0 < weight h d

variable {p q h}

theorem Stripe.zero (s : Stripe p q h a b c d) (r : Fin 3 → ℝ)
    (ha : 0 ≤ weight (combo p q h r) a)
    (hb : weight (combo p q h r) b ≤ 0)
    (hc : 0 ≤ weight (combo p q h r) c)
    (hd : weight (combo p q h r) d ≤ 0) : r = 0 := by
  rw [combo_dot,s.pa,mul_zero,zero_add] at ha
  rw [combo_dot,s.pc,mul_zero,zero_add] at hc
  rw [combo_dot,s.qb,mul_zero,add_zero] at hb
  rw [combo_dot,s.qd,mul_zero,add_zero] at hd
  have h₁ := two_signs s.qa s.qc s.ha s.hc ha hc
  have h₂ := two_signs (t:= -r 0) (u:= -r 2) s.pd s.pb s.hd s.hb
    (by simpa only [neg_mul,← neg_add,neg_nonneg] using hd)
    (by simpa only [neg_mul,← neg_add,neg_nonneg] using hb)
  have ht := le_antisymm (neg_nonneg.mp h₂.1) h₁.1
  have hu := neg_eq_zero.mp (h₂.2 (neg_eq_zero.mpr ht))
  funext i
  fin_cases i
  · exact hu
  · exact h₁.2 ht
  exact ht

end RankCompetition.NR01.Gale.Flag
