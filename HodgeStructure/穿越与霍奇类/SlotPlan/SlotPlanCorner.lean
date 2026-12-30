import SlotPlanBase

namespace SlotPlan

def choose (c v w : ℤ) := max 0 (max ((-v - c) / 2) (-c - w))

theorem side {c u p q w : ℤ} (n : 0 ≤ u) (h : -c - u ≤ w)
    (hp : -c ≤ p ∧ c ≤ p) (hq : -c - 2 * u ≤ q)
    (sum : 0 ≤ p + q) (hw : 0 ≤ w) (par : q % 2 = c % 2) :
    0 ≤ choose c q w ∧ choose c q w ≤ u ∧
    c + 2 * choose c q w ≤ p ∧ -c - 2 * choose c q w ≤ q := by
  unfold choose
  omega

theorem together {c q w : ℤ} (hw : 0 ≤ w) (par : q % 2 = c % 2) :
    mag (c + choose c q w - choose (-c) q w) ≤ w := by
  unfold choose mag
  omega

theorem corner (r : Row) {p q w : ℤ} (hp : front r ≤ p)
    (hq : back r ≤ q) (sum : 0 ≤ p+q) (hw : lo r ≤ w)
    (par : q % 2 = r.c % 2) :
    ∃ x y : ℤ, 0 ≤ x ∧ x ≤ r.u ∧ 0 ≤ y ∧ y ≤ r.v ∧
      mag (r.c + x - y) ≤ w ∧
      x + y + mag (r.c + x - y) ≤ p ∧
      mag (r.c + x - y) - x - y ≤ q := by
  unfold lo at hw
  unfold front mag at hp
  unfold back mag at hq
  obtain ⟨x0,x1,x2,x3⟩ := side (c:=r.c) (p:=p) (q:=q) (w:=w)
    r.hu (by omega) (by omega) (by omega) sum (by omega) par
  obtain ⟨y0,y1,y2,y3⟩ := side (c:=-r.c) (p:=p) (q:=q) (w:=w)
    r.hv (by omega) (by omega) (by omega) sum (by omega) (by omega)
  refine ⟨_,_,x0,x1,y0,y1,together (by omega) par,?_,?_⟩ <;> unfold mag <;> omega

end SlotPlan
