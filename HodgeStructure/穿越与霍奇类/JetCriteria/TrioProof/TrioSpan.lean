import TrioFirst
namespace TrioSpan
open TrioCore

def U (d : ℤ) : Row := ⟨4+3*d,-4*d,d,0⟩
def V (d : ℤ) : Row := ⟨-(2*d+3),4*d+4,-(2*d+1),0⟩

inductive Generated (d fee : ℤ) : Row → Prop where
  | input (v : Row) (ok : relation d v) (hc : cost d v ≤ fee) : Generated d fee v
  | scale (z : ℤ) {v : Row} (hv : Generated d fee v) : Generated d fee (times z v)
  | add {v w : Row} (hv : Generated d fee v) (hw : Generated d fee w) :
      Generated d fee (plus v w)

def enough (d fee : ℤ) : Prop := ∀ v : Row, relation d v → Generated d fee v

theorem relU (d : ℤ) : relation d (U d) := by
  simp only [relation,balance,U]
  ring

theorem relV (d : ℤ) : relation d (V d) := by
  simp only [relation,balance,V]
  ring

theorem relPlus {d : ℤ} {v w : Row}
    (hv : relation d v) (hw : relation d w) : relation d (plus v w) := by
  unfold relation at *
  rw [show balance d (plus v w) = balance d v + balance d w by
        simp only [balance,plus]; ring,hv,hw,add_zero]

theorem relTimes {d : ℤ} {v : Row} (z : ℤ)
    (hv : relation d v) : relation d (times z v) := by
  unfold relation at *
  rw [show balance d (times z v) = z * balance d v by
        simp only [balance,times]; ring,hv,mul_zero]

theorem sumZero {d fee : ℤ} (hd : 3 ≤ d) (hc : 14*fee < d^3)
    {v : Row} (h : Generated d fee v) : total v = 0 := by
  induction h with
  | input v hv hb =>
    rw [TrioFirst.forced hd hv (by omega)]
    simp only [total,basic]
    ring
  | @scale z v _ ih =>
    rw [show total (times z v) = z*total v by simp only [total,times];ring,
      ih,mul_zero]
  | @add v w _ _ ih jh =>
    rw [show total (plus v w) = total v + total w by simp only [total,plus];ring,
      ih,jh,add_zero]

theorem necessary {d fee : ℤ} (hd : 3 ≤ d)
    (h : enough d fee) : d^3 ≤ 14*fee := by
  by_contra! hc
  have hh := sumZero hd hc (h _ (relU d))
  simp only [total,U] at hh
  omega

end TrioSpan
