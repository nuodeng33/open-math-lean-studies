import SlotPlanLists

namespace SlotPlan

theorem reduce {r : Row} {rs : List Row} {a e : ℤ} (h : Meets (r::rs) a e) :
    ∃ x y : ℤ, 0 ≤ x ∧ x ≤ r.u ∧ 0 ≤ y ∧ y ≤ r.v ∧
    Meets rs (a+x+y) (e-mag (r.c+x-y)) := by
  simp only [Meets,tot] at h
  have k := triangle rs
  have l := parity rs
  have t := local_parity r
  have nn : 0 ≤ lo r := by unfold lo; omega
  obtain ⟨x,y,hx,ux,hy,vy,l₁,l₂,l₃⟩ :=
    corner r (p:=e-a-tot front rs) (q:=e+a-tot back rs) (w:=e-tot lo rs)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have gp := (residual_bound r x y hx ux hy vy).2.2.2
  refine ⟨x,y,hx,ux,hy,vy,?_⟩
  unfold Meets
  omega

theorem fill {rs : List Row} {a e : ℤ} (h : Meets rs a e) :
    ∃ d ≤ e, Plan rs a d := by
  induction rs generalizing a e with
  | nil =>
    refine ⟨mag a,?_,rfl⟩
    simp only [Meets,tot] at h
    unfold mag
    omega
  | cons r rs ih =>
    obtain ⟨x,y,hx,ux,hy,vy,h'⟩ := reduce h
    obtain ⟨d,hd,sol⟩ := ih h'
    refine ⟨d+mag (r.c+x-y),by omega,x,y,hx,ux,hy,vy,?_⟩
    rwa [Int.add_sub_cancel]

def floorBound (rs : List Row) (a : ℤ) :=
    tot lo rs + (a + tot front rs - tot lo rs) % 2

def value (rs : List Row) (a : ℤ) :=
    max (max (a+tot front rs) (-a+tot back rs)) (floorBound rs a)

theorem minimum {rs : List Row} {a e : ℤ} (h : Plan rs a e) :
    value rs a ≤ e := by
  have t := sound h
  unfold Meets at t
  unfold value floorBound
  omega

theorem realized (rs : List Row) (a : ℤ) : Plan rs a (value rs a) := by
  have t := parity rs
  have k : Meets rs a (value rs a) := by
    unfold Meets value floorBound
    omega
  obtain ⟨d,hd,u⟩ := fill k
  rwa [show value rs a = d from Int.le_antisymm (minimum u) hd]

end SlotPlan
