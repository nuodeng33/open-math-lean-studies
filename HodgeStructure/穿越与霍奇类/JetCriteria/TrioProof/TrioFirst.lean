import TrioCost
namespace TrioFirst
open TrioCore TrioCost

theorem shortInt {d t x : ℤ} (hd : 0 < d) (ht : -d < t ∧ t < d)
    (h : d*x + t = 0) : x = 0 ∧ t = 0 := by
  have hx : x = 0 := by
    rcases lt_trichotomy x 0 with hx|hx|hx
    · have := mul_le_mul_of_nonneg_left (show x ≤ -1 by omega) hd.le
      omega
    · exact hx
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ x by omega) hd.le
      omega
  rw [hx,mul_zero,zero_add] at h
  exact ⟨hx,h⟩

theorem forced {d : ℤ} {v : Row} (hd : 3 ≤ d)
    (hv : relation d v) (hc : 14*cost d v < d^3) : v = basic v.a := by
  obtain ⟨_,b,c,e⟩ := tiny hd hc
  have hb := abs_le.mp (le_refl |v.b|)
  have hc' := abs_le.mp (le_refl |v.c|)
  have he := abs_le.mp (le_refl |v.e|)
  have l : -d < last v ∧ last v < d := by unfold last; omega
  have f : -d < first v ∧ first v < d := by unfold first; omega
  unfold relation at hv
  rw [moments] at hv
  obtain ⟨lower,last0⟩ := shortInt (by omega) l hv
  obtain ⟨total0,first0⟩ := shortInt (by omega) f lower
  unfold total at total0
  unfold first at first0
  unfold last at last0
  have hb0 : v.b = -3*v.a := by omega
  have hc0 : v.c = 3*v.a := by omega
  have he0 : v.e = -v.a := by omega
  exact congrArg (fun w : Row => w) (by
    unfold basic
    rw [←hb0,←hc0,←he0])

theorem exactMin {d : ℤ} (hd : 512 ≤ d) :
    relation d (basic 1) ∧ cost d (basic 1) = 24*d^2+72*d+56 ∧
    ∀ v : Row, relation d v → v ≠ basic 0 → cost d (basic 1) ≤ cost d v := by
  have one : cost d (basic 1) = 24*d^2+72*d+56 := by
    rw [baseCost,abs_of_nonneg (by decide : (0:ℤ) ≤ 1),mul_one]
  refine ⟨basicRelation d 1,one,?_⟩
  intro v hv hn
  by_contra! h
  have hc : 14*cost d v < d^3 := by
    have lim := mul_le_mul_of_nonneg_left hd (sq_nonneg d)
    have lim' := mul_le_mul_of_nonneg_left hd (show 0 ≤ d by omega)
    linarith only [hd,lim,lim',h,one]
  have eq := forced (by omega) hv hc
  have n : v.a ≠ 0 := fun hh => hn (eq.trans (congrArg basic hh))
  rw [one,eq,baseCost] at h
  have h1 : 1 ≤ |v.a| := by
    have := abs_le.mp (le_refl |v.a|)
    omega
  have h2 : 0 ≤ 24*d^2+72*d+56 := by nlinarith
  exact h.not_ge (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 h2)

end TrioFirst
