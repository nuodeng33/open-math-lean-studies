import Std

/-! Scalar consequences of the Fourier and graph identities.

All entries, including the supplied norm bounds, are rational here.
The hypotheses about the geometric transforms and their integrals are external.
The one-probe formula avoids the need to formalize density of circles. -/
namespace Kummer.Hidden

def measurement (b x u t : Rat) : Rat := (b-t^2)*x + 2*t*u

def observed (b x u M : Rat) : Prop :=
  ∀ t, measurement b x u t ≤ (b+t^2)*M

theorem circle (b t : Rat) :
    (b-t^2)^2+b*(2*t)^2 = (b+t^2)^2 := by grind

theorem remainder (b x u t : Rat) :
    (b*x^2+u^2)*(b+t^2)^2-b*(measurement b x u t)^2 =
    (u*(b-t^2)-2*b*t*x)^2 := by
  unfold measurement
  grind

theorem oneProbe (b x u M t : Rat)
    (hM : 0 ≤ M+x) (ht : t*(M+x)=u)
    (h : measurement b x u t ≤ (b+t^2)*M) :
    b*x^2+u^2 ≤ b*M^2 := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h hM
  unfold measurement at h h1
  rw [←ht] at h1 ⊢
  grind

theorem criterion (b x u M : Rat)
    (hx : 0 ≤ x) (hm : 0 ≤ M)
    (h : observed b x u M) : b*x^2+u^2 ≤ b*M^2 := by
  by_cases hh : M+x=0
  · have z : M=0 := by grind
    have x0 : x=0 := by grind
    have h1 := h 1
    have h2 := h (-1)
    unfold measurement at h1 h2
    rw [z,x0] at h1 h2 ⊢
    grind
  · exact oneProbe b x u M (u/(M+x)) (by grind) (Rat.div_mul_cancel hh) (h _)

theorem converse (b x u M : Rat)
    (hb : 0 < b) (hm : 0 ≤ M)
    (h : b*x^2+u^2 ≤ b*M^2) : observed b x u M := by
  intro t
  have ht : 0 ≤ t^2 := by
    by_cases h0 : 0 ≤ t
    · exact Rat.pow_nonneg h0
    · have := Rat.mul_nonneg (show 0 ≤ -t by grind) (show 0 ≤ -t by grind)
      grind
  have h0 : 0 ≤ b+t^2 := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.pow_nonneg (n:=2) h0)
  have h2 := remainder b x u t
  have h3 : 0 ≤ (u*(b-t^2)-2*b*t*x)^2 := by
    generalize u*(b-t^2)-2*b*t*x = a
    by_cases ha : 0 ≤ a
    · exact Rat.pow_nonneg ha
    · have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -a by grind)
      grind
  have hs : (measurement b x u t)^2 ≤ ((b+t^2)*M)^2 := by
    apply Rat.le_of_mul_le_mul_left _ hb
    have h4 : b*((b+t^2)*M)^2 = b*M^2*(b+t^2)^2 := by grind
    rw [h4]
    generalize (b*x^2+u^2)*(b+t^2)^2 = p at h1 h2
    generalize (u*(b-t^2)-2*b*t*x)^2 = q at h2 h3
    generalize b*(measurement b x u t)^2 = t1 at h2 ⊢
    exact Rat.le_trans (show t1 ≤ p by grind) h1
  have hn := Rat.mul_nonneg h0 hm
  by_cases hl : measurement b x u t ≤ (b+t^2)*M
  · exact hl
  have := Rat.mul_pos
      (show 0 < measurement b x u t - (b+t^2)*M by grind)
      (show 0 < measurement b x u t + (b+t^2)*M by grind)
  grind

theorem iff_bound (b x u M : Rat) (hb : 0 < b) (hx : 0 ≤ x) (hm : 0 ≤ M) :
    observed b x u M ↔ b*x^2+u^2 ≤ b*M^2 :=
  ⟨criterion b x u M hx hm, converse b x u M hb hm⟩

theorem no_extra (b M u : Rat) (hm : 0 ≤ M)
    (h : observed b M u M) : u=0 := by
  have h1 := criterion b M u M hm hm h
  by_cases h0 : u=0
  · exact h0
  by_cases hp : 0 < u
  · have := Rat.mul_pos hp hp
    grind
  · have := Rat.mul_pos (show 0 < -u by grind) (show 0 < -u by grind)
    grind

/-- `b` and `B` are the original torus charge and top coefficient.
The invariant fourth-degree coefficient is `κ²`, and `U` is the squared hidden norm. -/
theorem fromGraph (b B κ U : Rat)
    (h4 : B-b=κ^2) (h8 : 2*b^2-2*b*B+2*U=0) : U=b*κ^2 := by
  rw [←h4]
  grind

theorem pureSplit (b B κ U c : Rat)
    (h4 : B-b=κ^2) (h8 : 2*(b-c)^2-2*(b-c)*(B-c)+2*U=0) :
    b*κ^2-U = c*κ^2 := by
  have := fromGraph (b-c) (B-c) κ U (by grind) h8
  grind

theorem pureDetect (b B κ U c : Rat)
    (hk : 0 < κ) (h4 : B-b=κ^2) (h8 : 2*(b-c)^2-2*(b-c)*(B-c)+2*U=0) :
    U < b*κ^2 ↔ 0 < c := by
  have hh := pureSplit b B κ U c h4 h8
  have hk2 : 0 < κ^2 := by have := Rat.mul_pos hk hk; grind
  constructor
  · intro h
    by_cases hc : 0 < c
    · exact hc
    · have := Rat.mul_nonneg (show 0 ≤ -c by grind) (show 0 ≤ κ^2 by grind)
      grind
  · intro h
    have := Rat.mul_pos h hk2
    grind

/-- The two orthogonal parts of the twisting direction have squared norms y, z. -/
theorem afterTransform (a' s κ y z b U L : Rat)
    (hs : s=b+y+z) (hu : U=b*κ^2) (hl : L=κ^2*y+U)
    (ha : s^2*(a'-1)=s*κ^2-L) :
    s^2*(a'-1)=κ^2*z := by
  grind

theorem keepUnit (a' s κ y z b U L : Rat)
    (hs : s=b+y+z) (hu : U=b*κ^2) (hl : L=κ^2*y+U)
    (ha : s^2*(a'-1)=s*κ^2-L) (hp : 0<s) (hk : 0<κ) :
    a'=1 ↔ z=0 := by
  have hh := afterTransform a' s κ y z b U L hs hu hl ha
  have hk2 : 0 < κ^2 := by have := Rat.mul_pos hk hk; grind
  have hs2 : 0 < s^2 := by have := Rat.mul_pos hp hp; grind
  constructor
  · intro h
    rw [h] at hh
    have hh2 : κ^2*z=κ^2*0 := by grind
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_left (by rw [hh2]; exact Rat.le_refl) hk2)
      (Rat.le_of_mul_le_mul_left (by rw [hh2]; exact Rat.le_refl) hk2)
  · intro h
    rw [h] at hh
    have hh2 : s^2*a'=s^2*1 := by grind
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_left (by rw [hh2]; exact Rat.le_refl) hs2)
      (Rat.le_of_mul_le_mul_left (by rw [hh2]; exact Rat.le_refl) hs2)

#print axioms circle
#print axioms remainder
#print axioms oneProbe
#print axioms criterion
#print axioms converse
#print axioms iff_bound
#print axioms no_extra
#print axioms fromGraph
#print axioms pureSplit
#print axioms pureDetect
#print axioms afterTransform
#print axioms keepUnit
end Kummer.Hidden
