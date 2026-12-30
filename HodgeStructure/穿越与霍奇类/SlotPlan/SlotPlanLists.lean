import SlotPlanCorner

namespace SlotPlan

def tot (f : Row → ℤ) : List Row → ℤ
  | [] => 0
  | r :: rs => f r + tot f rs

def Plan : List Row → ℤ → ℤ → Prop
  | [], a, e => e = mag a
  | r :: rs, a, e =>
    ∃ x y : ℤ, 0 ≤ x ∧ x ≤ r.u ∧ 0 ≤ y ∧ y ≤ r.v ∧
    Plan rs (a+x+y) (e - mag (r.c+x-y))

def Meets (rs : List Row) (a e : ℤ) : Prop :=
    a + tot front rs ≤ e ∧ -a + tot back rs ≤ e ∧
    tot lo rs ≤ e ∧ e % 2 = (a + tot front rs) % 2

theorem triangle (rs : List Row) :
    tot front rs + tot back rs ≤ 2 * tot lo rs := by
  induction rs with
  | nil => simp [tot]
  | cons r rs ih =>
    have k := local_triangle r
    simp only [tot]
    omega

theorem parity (rs : List Row) :
    tot front rs % 2 = tot back rs % 2 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have k := local_parity r
    simp only [tot]
    omega

theorem residual_bound (r : Row) (x y : ℤ)
    (hx : 0 ≤ x) (ux : x ≤ r.u) (hy : 0 ≤ y) (vy : y ≤ r.v) :
    lo r ≤ mag (r.c+x-y) ∧
    front r ≤ x+y+mag (r.c+x-y) ∧
    back r ≤ mag (r.c+x-y)-x-y ∧
    (x+y+mag (r.c+x-y)) % 2 = front r % 2 := by
  unfold front back mag lo
  omega

theorem sound {rs : List Row} {a e : ℤ} (h : Plan rs a e) : Meets rs a e := by
  induction rs generalizing a e with
  | nil =>
    simp only [Plan,mag] at h
    simp only [Meets,tot]
    omega
  | cons r rs ih =>
    obtain ⟨x,y,hx,ux,hy,vy,t⟩ := h
    have lb := residual_bound r x y hx ux hy vy
    have b := ih t
    simp only [Meets,tot] at b ⊢
    omega

end SlotPlan
