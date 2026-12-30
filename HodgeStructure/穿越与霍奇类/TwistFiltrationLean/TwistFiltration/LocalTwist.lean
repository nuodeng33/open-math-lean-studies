/-! Integral formulas before reduction on a punctured surface. -/
namespace TwistFiltration

variable {R : Type} [Lean.Grind.CommRing R]

def minor (a b x y : R) := (b-1)*x - (a-1)*y

theorem boundary (a b x y : R) :
    a * minor a b x y + a * (-minor a b x y) = 0 := by grind

theorem principal (a b t : R) :
    minor a b ((a-1)*t) ((b-1)*t) = 0 := by
  unfold minor
  grind

theorem crossed_pair (a b x y : R) :
    (1-a)*(x+a*y) + a*b*x - x = a*minor a b x y ∧
    (1-b)*(x+a*y) + a*b*y - y = -minor a b x y := by
  unfold minor
  grind

theorem common_factor (a b r i j x y : R) (ha : a-1=r*i) (hb : b-1=r*j) :
    minor a b x y = r*(j*x-i*y) := by
  unfold minor
  grind

theorem divided_pair (a b r i j x y : R) (ha : a-1=r*i) (hb : b-1=r*j) :
    (1-a)*(x+a*y)+a*b*x-x = r*(a*(j*x-i*y)) ∧
    (1-b)*(x+a*y)+a*b*y-y = r*(-(j*x-i*y)) := by
  obtain ⟨h,k⟩ := crossed_pair a b x y
  have ht := common_factor a b r i j x y ha hb
  grind

theorem repeat_minor (a b x y : R) :
    minor a b (a*minor a b x y) (-minor a b x y) =
      (a*b-1)*minor a b x y := by
  unfold minor
  grind

theorem commutator (a b l s t x y : R) (ha : a-1=l*s) (hb : b-1=l*t) :
    (1-b)*x+(a-1)*y = l*(s*y-t*x) := by grind

theorem divided_handle (a b l s t x y u r i : R)
    (ha : a-1=l*s) (hb : b-1=l*t) (hu : u-1=r*i) :
    (1-u)*(-((1-b)*x+(a-1)*y))=r*l*(i*(s*y-t*x)) := by
  rw [commutator a b l s t x y ha hb]
  grind

end TwistFiltration
