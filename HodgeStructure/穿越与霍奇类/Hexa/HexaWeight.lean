import HexaCross
import Mathlib.Tactic.FieldSimp

namespace HodgeSix

def variance (p a b : ℚ) := ((1-p)*a^2 + p*b^2 - ((1-p)*a+p*b)^2)/2

theorem weight_square (p a b : ℚ) :
    variance p a b = p*(1-p)*(b-a)^2/2 := by
  unfold variance
  ring

def directWeight (p : ℚ) := 2*(1-p)
def dualWeight (p t : ℚ) := p*t^2/2
def extraWeight (p t : ℚ) := 2*p*(1-p)*t

theorem defect (p t : ℚ) :
    directWeight p * dualWeight p t - (extraWeight p t)^2 =
      p*(1-p)*t^2*(2*p-1)^2 := by
  unfold directWeight dualWeight extraWeight
  ring

theorem forced (p t : ℚ) (hp : 0 < p) (hs : p < 1) (ht : 0 < t)
    (h : directWeight p = dualWeight p t)
    (k : directWeight p = extraWeight p t) :
    p = 1/2 ∧ t = 2 := by
  have hz : p*(1-p)*t^2*(2*p-1)^2 = 0 := by
    rw [← defect, ← h, ← k]
    ring
  have he := (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (mul_ne_zero hp.ne' (sub_pos.mpr hs).ne') (pow_ne_zero 2 ht.ne'))
  have hv : p = 1/2 := by
    have hk : 2*p-1 = 0 := by simpa using he
    linarith
  refine ⟨hv, ?_⟩
  rw [hv,directWeight,extraWeight] at k
  linarith

def portion (k : ℚ) := 12/(12+3*k)

theorem four_eq (k : ℚ) (hk : 0 < k) (t : ℚ) (ht : 0 < t) :
    (directWeight (portion k) = dualWeight (portion k) t ∧
     directWeight (portion k) = extraWeight (portion k) t) ↔
    k = 4 ∧ t = 2 := by
  have ha : 0 < 12+3*k := by linarith
  constructor
  · rintro ⟨h1,h2⟩
    have hp : 0 < portion k := div_pos (by norm_num) ha
    have hq : portion k < 1 := (div_lt_iff₀ ha).mpr (by linarith)
    obtain ⟨h,t2⟩ := forced _ _ hp hq ht h1 h2
    unfold portion at h
    rw [div_eq_iff ha.ne'] at h
    exact ⟨by linarith,t2⟩
  · rintro ⟨rfl,rfl⟩
    norm_num [directWeight,dualWeight,extraWeight,portion]

theorem axes :
    (4:ℚ)*3 + 12 = 24 ∧ portion 4 = 1/2 ∧
    directWeight (portion 4) = 1 ∧
    dualWeight (portion 4) 2 = 1 ∧ extraWeight (portion 4) 2 = 1 := by
  norm_num [portion,directWeight,dualWeight,extraWeight]

theorem purity (u v : ℚ) (a b c d : Row) :
    (1-portion 4)*(-4)*u + portion 4*(-3)*2^4/12*v +
       variance (portion 4) 0 (-2) * sq5 a b c d =
         -(inverseImage u v a b c d)/3 := by
  rw [spinSeven,weight_square,(axes.2.1)]
  ring

theorem slopes (s : ℚ) (h : 0 < s) (hs : s < 1) :
    0 < 2*s/(1-s^2) ∧
    2*s/(1-s^2) - 2*(2/(1+s)-2/(1-s)) = 10*s/(1-s^2) ∧
    0 < 10*s/(1-s^2) := by
  have ha : 0 < 1-s := by linarith
  have hb : 0 < 1+s := by linarith
  have hc : 0 < 1-s^2 := by nlinarith
  refine ⟨div_pos (by linarith) hc, ?_, div_pos (by linarith) hc⟩
  field_simp
  ring

end HodgeSix
