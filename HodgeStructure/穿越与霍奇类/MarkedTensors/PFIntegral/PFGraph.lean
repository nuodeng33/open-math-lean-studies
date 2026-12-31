import PFSurface

namespace PFInt
section
variable {R : Type} [CommRing R]
variable (a b c w h q : R)

def graphSupport := (a+q*c)*(h+c+w)
def vertical := b-q*w
def graphPeriod := (a-b)*(c*w-h*(c+w)+2*h^2)

theorem graphExpansion (sc : c^2=0) :
    graphSupport a c w h q = residual a c w q + h*(a+q*c) := by
  calc
    _ = residual a c w q + h*(a+q*c)+q*c^2 := by
      unfold graphSupport residual
      ring
    _ = _ := by rw [sc];ring

theorem graphDegree (sc : c^2=0) (sw : w^2=0) :
    graphSupport a c w h q * (b*w) =
      a*b*c*w + h*(a+q*c)*b*w := by
  rw [graphExpansion a c w h q sc]
  calc
    _ = a*b*c*w + h*(a+q*c)*b*w + b*(a+q*c)*w^2 := by
      unfold residual
      ring
    _ = _ := by rw [sw];ring

theorem graphLift (sa : a^2=0) (sb : b^2=0) (sc : c^2=0) (sw : w^2=0) :
    (2*q)*graphSupport a c w h q =
      (2*q*h+low a b c w q)*correction a b c w q+2*q*h*vertical b w q := by
  rw [graphExpansion a c w h q sc,mul_add,←liftColumns a b c w q sa sb sc sw]
  unfold vertical correction
  ring

theorem graphTorsion (sa : a^2=0) (sb : b^2=0) (sc : c^2=0) (sw : w^2=0)
    (hyp : 2*q*h+low a b c w q=0) (f p : R) (cup : f*h=p) :
    2*q * (f*graphSupport a c w h q-p*vertical b w q) = 0 := by
  rw [←cup]
  calc
    _ = f*(2*q*graphSupport a c w h q) - f*(2*q*h*vertical b w q) := by ring
    _ = _ := by rw [graphLift a b c w h q sa sb sc sw,hyp];ring

theorem graphCancellation {G : Type} [AddCommGroup G] [Module R G]
    (sa : a^2=0) (sb : b^2=0) (sc : c^2=0) (sw : w^2=0)
    (hyp : 2*q*h+low a b c w q=0)
    (t u e : G) (compatible : t=(2*q) • u) (point : h • u=e) :
    graphSupport a c w h q • t = vertical b w q • ((2*q) • e) := by
  rw [compatible,←point,←mul_smul,←mul_smul,←mul_smul]
  congr 1
  rw [mul_comm (graphSupport a c w h q),graphLift a b c w h q sa sb sc sw,hyp]
  ring

theorem graphPrimitive (sa : a^2=0) (sb : b^2=0) (sc : c^2=0) (sw : w^2=0)
    (sh : h^3=0) :
    (2*q*h+low a b c w q)*graphPeriod a b c w h = 0 := by
  calc
    _ = (a^2-b^2)*(c*w-h*(c+w)+2*h^2)+
      q*(a-b)*(4*h^3+c^2*(w-h)+w^2*(c-h)) := by
        unfold low graphPeriod
        ring
    _ = 0 := by rw [sa,sb,sc,sw,sh];ring

theorem graphPairing (sb : b^2=0) (sw : w^2=0)
    (p : R) (sh : h*p=0) :
    graphPeriod a b c w h * (p*vertical b w q) = p*a*b*c*w := by
  calc
    _ = p*a*b*c*w + (a-b)*(2*h-c-w)*(h*p)*(b-q*w) -
      p*b^2*c*w - q*p*(a-b)*c*w^2 := by unfold graphPeriod vertical; ring
    _ = _ := by rw [sb,sw,sh];ring

end
end PFInt
