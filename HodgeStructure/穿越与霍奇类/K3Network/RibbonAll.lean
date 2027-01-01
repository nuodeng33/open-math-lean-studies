import RibbonLinear

namespace KSRibbon
variable {R K : Type} [Ring R] [CommRing K] [Algebra K R] {u t : K} {a b c : R}

theorem x_fixed (h : Table a b c) : Commute (x a c) (point a b c) := by
  have A : Commute (x a c) a := comm_x_a h
  have B : Commute (x a c) b := comm_x_b h
  have C : Commute (x a c) c := comm_x_c h
  exact (A.add_right B).add_right C

theorem y_fixed (h : Table a b c) : point a b c * y a b c * point a b c =
    y a b c * point a b c := by
  have C : point a b c * (a*c) * point a b c = y a b c * point a b c := corner h
  rw [mul_assoc,← C,← mul_assoc,← mul_assoc,point_valid h]

theorem match_band (V : Type) [AddCommGroup V] [Module K V] [Module R V]
    [SMulCommClass R K V] (ht : u*t=1)
    (h : band a b c * band a b c = band a b c) :
    let F := x a c
    let G := y a b c
    let P := point a b c
    let Q := vary u t a b c
    Commute F G ∧ G^2=F*G-F^3 ∧ Commute F P ∧ P*G*P=G*P ∧ P*P=P ∧ Q*Q=Q ∧
    Nonempty ((onePart K V Q) ≃ₗ[K]
      (twoPart K V ((1-d₀ u t F)*P) (d₁ u t F G*P) (d₂ u t F G*P) (d₀ u t F*P))) := by
  have ht' := of_valid a b c h
  obtain ⟨_,_,_,_,w⟩ := forward ht' ht
  exact ⟨comm_x_y ht',curve ht',x_fixed ht',y_fixed ht',point_valid ht',
    point_valid (adjust ht' ht),⟨split_equiv w⟩⟩

theorem certified_band (V : Type) [AddCommGroup V] [Module K V] [Module R V]
    [SMulCommClass R K V] (ht : u*t=1) (h : Table a b c) :
    b*a = a*(1-b) ∧ (b*b-b)*a = -(a*(c*a)) ∧
    let F := x a c
    let G := y a b c
    let P := point a b c
    let Q := vary u t a b c
    Commute F G ∧ G^2=F*G-F^3 ∧ Commute F P ∧ P*G*P=G*P ∧ P*P=P ∧ Q*Q=Q ∧
    Nonempty ((onePart K V Q) ≃ₗ[K]
      (twoPart K V ((1-d₀ u t F)*P) (d₁ u t F G*P) (d₂ u t F G*P) (d₀ u t F*P))) := by
  exact ⟨preserve_left h,act_left h,match_band V ht (valid a b c h)⟩

end KSRibbon