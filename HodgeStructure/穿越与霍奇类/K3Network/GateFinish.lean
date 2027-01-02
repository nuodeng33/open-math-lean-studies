import GateRoot

namespace KSReturn

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]

def UnitTable (f : R →+* K) (X Y a F : R) : Prop :=
  ∃ r₁ r₂ r₃ r₄ s : R,
    X*r₁+(a-X)*r₂+(-a-Y)*r₃+Y*r₄=0 ∧
    s^2=F*r₁*r₂*r₃*r₄ ∧
    f r₁=1 ∧ f r₂=1 ∧ f r₃=1 ∧ f r₄=1 ∧ f s=1

def trans (X Y a u : R) := 1+(X-a-Y)*u

theorem pairSum (X Y a u F z D : R)
    (h : z^2=F*trans X Y a u + (a-X*Y*u)*D) :
    let T := trans X Y a u
    let M := 1+X*u
    let P := F*T
    let Q := P+X*T*D
    X*(T*z^2)+(a-X)*(M*P)+(-a-Y)*Q+Y*(M*Q)=0 ∧
      (z*P*M*Q)^2 = F*(T*z^2)*(M*P)*Q*(M*Q) := by
  dsimp only
  constructor
  · rw [h]
    unfold trans
    ring
  · ring

theorem fromRoot (f : R →+* K) (q : R →+* S) (X Y a u F z : R)
    (e : q a = q (X*Y)*q u)
    (ker : ∀ x : R, q x = 0 → a-X*Y*u ∣ x)
    (hu : f u=0) (hF : f F=1) (hX : f X=0) (hz : f z=1)
    (h : (q z)^2 = q (F * ((1+X*u)*(1-Y*u)))) :
    UnitTable f X Y a F := by
  have ht : q ((1+X*u)*(1-Y*u)) = q (trans X Y a u) := by
    unfold trans
    simp only [map_mul,map_add,map_sub,map_one,e]
    ring
  have hsub : q (z^2 - F * trans X Y a u)=0 := by
    rw [map_sub,map_pow,h,map_mul,map_mul q F (trans X Y a u),ht,sub_self]
  obtain ⟨D,hD⟩ := ker _ hsub
  have he : z^2=F*trans X Y a u + (a-X*Y*u)*D := by
    linear_combination hD
  let T := trans X Y a u
  let M := 1+X*u
  let P := F*T
  let Q := P+X*T*D
  have l := pairSum X Y a u F z D he
  refine ⟨T*z^2,M*P,Q,M*Q,z*P*M*Q,l.1,l.2,?_⟩
  simp [Q,P,T,M,trans,hu,hF,hX,hz]

end KSReturn