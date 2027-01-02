import SegEval
import Mathlib.Algebra.Ring.Hom.Defs

namespace KSSegre
variable {R K : Type} [CommRing R] [CommRing K]

theorem firstBatch (X Y u a : R) :
    X*first X Y u a+(a-X)*(1+X*u) = a-X*Y*u ∧
    X*first X Y u a+(a-X)*(1+X*u)+(-a-Y)+Y*(1+X*u)=0 := by
  unfold first
  constructor <;> ring

theorem update (B C D E k g F T M S : R)
    (h : B+C+D+E=0)
    (hS : S^2 = g^2*F*T+(B+C)*k) :
    let p := g^2*F*T
    let q := p+B*k
    B*S^2+C*p+D*q+E*q=0 ∧ (S*g*F*T*M*q)^2=F*(T*S^2)*(M*p)*q*(M*q) := by
  dsimp only
  constructor
  · linear_combination (g^2*F*T+B*k)*h + B*hS
  · ring

def Table (f : R →+* K) (X Y a F v : R) : Prop :=
  ∃ r₁ r₂ r₃ r₄ s : R,
    X*r₁+(a-X)*r₂+(-a-Y)*r₃+Y*r₄=0 ∧
    s^2=F*r₁*r₂*r₃*r₄ ∧
    f r₁=f v^2 ∧ f r₂=f v^2 ∧ f r₃=f v^2 ∧ f r₄=f v^2 ∧ f s=f v^4

theorem finish (f : R →+* K) (X Y a F u S k g : R)
    (hX : f X = 0) (hY : f Y = 0) (ha : f a = 0) (hF : f F = 1) (hs : f S = f g)
    (hS : S^2 = g^2*F*first X Y u a+(a-X*Y*u)*k) :
    Table f X Y a F g := by
  obtain ⟨h₁,h₂⟩ := firstBatch X Y u a
  rw [← h₁] at hS
  let T := first X Y u a
  let M := 1+X*u
  let p := g^2*F*T
  let q := p+X*T*k
  have ht : f T = 1 := by simp [T,first,hX,hY,ha]
  have hm : f M = 1 := by simp [M,hX]
  have hp : f p = f g^2 := by simp [p,hF,ht]
  have hq : f q = f g^2 := by simp [q,hp,hX]
  have hb := update _ _ _ _ k g F T M S h₂ hS
  refine ⟨T*S^2,M*p,q,M*q,S*g*F*T*M*q,?_,hb.2,?_,?_,hq,?_,?_⟩
  · simpa only [M,q,p,T,mul_assoc] using hb.1
  · simp [ht,hs]
  · simp [hm,hp]
  · simp [hm,hq]
  · simp [hs, hF, ht, hm, hq]
    ring

end KSSegre
