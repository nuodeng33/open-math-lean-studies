import TridentOne
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Rat

namespace Cross
variable {I : Type*}

def leftT (s d : ℤ) (w : Series I) : I → ℚ :=
  fun i => (phi s (w.l i) (w.n i) : ℚ)*divH s d (w.m i)

def rightT (s d : ℤ) (w : Series I) : I → ℚ :=
  fun i => (divH s d (w.l i) : ℚ)*phi s (w.m i) (w.n i)

def target (s d : ℤ) (w : Series I) (v : Coef) (D H : I → ℚ) : I → ℚ :=
  fun i => v.a*D i + v.b*leftT s d w i + v.c*rightT s d w i + v.e*H i

theorem rebuild (s d : ℤ) (w : Series I) (v : Coef) (D H : I → ℚ)
    {t : Integral} (h : spans s v t) :
    target s d w v D H =
    t.a • D + t.b • values s d w + t.c • rightT s d w + t.e • H := by
  obtain ⟨a,b,c,e⟩ := h
  funext i
  simp only [target, Pi.add_apply, Pi.smul_apply]
  simp only [zsmul_eq_mul, a,b,c,e]
  have hl : (s : ℚ)*values s d w i = leftT s d w i - rightT s d w i :=
    congrFun (all_scaled s d w) i
  rw [mul_comm (s : ℚ) v.b,mul_assoc v.b,hl]
  ring

theorem in_span (s d : ℤ) (w : Series I) (v : Coef)
    (D H : I → ℚ) (A : AddSubgroup (I → ℚ))
    (h : tests s d v) (hD : D ∈ A) (hH : H ∈ A)
    (hR : rightT s d w ∈ A) (hz : values s d w ∈ A) :
    target s d w v D H ∈ A := by
  obtain ⟨t,ht⟩ := (five_iff s d v).mp h
  rw [rebuild s d w v D H ht]
  exact A.add_mem (A.add_mem (A.add_mem (A.zsmul_mem hD _)
    (A.zsmul_mem hz _)) (A.zsmul_mem hR _)) (A.zsmul_mem hH _)

end Cross
