import KSFinalModePair

namespace KSFinal
noncomputable section
namespace Quartic

open KSFull KSFinal.Actual
variable {d : ℚ}


def closed (R : Submodule ℚ QMat) : Prop := ∀ x∈R, ∀ y∈R, br x y∈R

def containsParts (p : Parameters d) (R : Submodule ℚ QMat) : Prop :=
  constantPart p∈R ∧ C1 p∈R ∧ C2 p∈R ∧ C3 p∈R

theorem numerical_gap {x y z w : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hw : 0 < w) (h : 16*(y+z+w)<x) :
    2*(4*x*y+4*z*w) < (x+y-(z+w))^2 := by
  have hh : 15*x/16 < x+y-(z+w) := by linarith
  have hr := mul_lt_mul_of_pos_left h hx
  have hl := mul_lt_mul_of_pos_right (show z<x by linarith) hw
  have ht := sq_lt_sq₀ (by positivity : 0 ≤ 15*x/16)
    (show 0 ≤ x+y-(z+w) by linarith) |>.mpr hh
  nlinarith [mul_pos hx hz]

variable (hd : 0<d) (p : Parameters d) (R : Submodule ℚ QMat)
    (hr : closed R) (hc : containsParts p R)
include hd hr hc

theorem isolate (i j k : Fin 3) (h : j ≠ k)
    (eq : rate p i.succ + rate p j.succ + rate p k.succ =
      rate p 1 + rate p 2 + rate p 3)
    (r : ℚ) (he : moving p i + r • sidePart (d:=d) j k ∈ R) :
    moving p i ∈ R := by
  have ha := mixed_frequencies p i.succ 0 (Fin.succ_ne_zero _) (p.b*p.c) (p.a*p.e)
  have hb := mixed_frequencies p j.succ k.succ
    (fun e => h (Fin.succ_injective _ e)) r r
  have hz (x) (hx : x ∈ R) : fAd p x ∈ R :=
    R.smul_mem _ (hr _ hc.1 _ (hr _ hc.1 x hx))
  have h1 := rate_pos p hd 0
  have h2 := rate_pos p hd i.succ
  have h3 := rate_pos p hd j.succ
  have h4 := rate_pos p hd k.succ
  have ht := rate_bound p
  rw [← eq] at ht
  have gap := numerical_gap h1 h2 h3 h4 ht
  rw [mul_assoc 4, mul_comm (rate p 0) _,← mul_assoc 4,
    add_comm (rate p 0) _] at gap
  rw [sidePart,smul_add] at he
  exact Frequency.separate (fAd p) R hz _ _ _ _ _ _ ha.2 hb.2
    (by unfold spread;positivity) gap he

theorem all_high (i : Fin 3) : moving p i ∈ R := by
  fin_cases i
  · exact isolate hd p R hr hc 0 1 2 (by decide) rfl _ hc.2.1
  · exact isolate hd p R hr hc 1 0 2 (by decide) (by
      change rate p 2+rate p 1+rate p 3 = _
      abel) _ hc.2.2.1
  · exact isolate hd p R hr hc 2 0 1 (by decide) (by
      change rate p 3+rate p 1+rate p 2 = _
      abel) _ hc.2.2.2

end Quartic
end
end KSFinal
