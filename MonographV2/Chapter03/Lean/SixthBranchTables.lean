import SixthBranchNormalize
import SixthBranchHull

/-! The remaining comparison uses coefficient identities on ordinary
polynomials with o²=V. All eleven rows are kept in their original order.
Inputs here do not quantify over formal solutions or physical points. -/
namespace MF25.ReflectionSixthPacket.Lift.Poly
open Chart RatJet RatJet.Sixth RatJet.Sixth.Solution Reduction MultiplicationBudget
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 30000
variable {K E R κ Γ : Type} [Field K] [CharZero K] [Field E] [CharZero E]
    [CommRing R] [Field κ] [CharZero κ] [LinearOrderedCommGroupWithZero Γ]

def outerInput (Z : E) (u : Column E) : Column E := fun i => Z^(firstWeight i)*u i

def innerInput (y Z : E) (u : Column E) : Column E :=
  fun i =>
    match i.val with
    | 0 => 3*Z*y/8+Z^4*u 0
    | 1 => Z^4*u 1
    | 2 => Z^2*u 2
    | 3 => Z^2*u 3
    | 4 => Z^4*u 4
    | 5 => Z^4*u 5
    | 6 => Z*y/16+Z^4*u 6
    | 7 => Z^4*u 7
    | 8 => Z^3*u 8
    | 9 => Z^2*u 9
    | _ => Z^7*u 10

def odd (o : E) (i : Fin 11) :=
  if i.val=5 ∨ i.val=8 then (1:E) else o

def deepOrder : Fin 11 → ℕ := ![4,8,4,8,4,2,2,3,4,4,2]

structure Tables (s : Pair K) (γ : K →+* E) (m : AffineB.Labels E) : Prop where
  label : m 30=γ (s.b 10)
  outer : ∀ Z u o, o^2=Z^4*u 4 → ∀ i,
    Source.core m Z (outerInput Z u) o i=odd o i*Z^order i*atPoint s.outer γ u Z i
  inner : ∀ Z u o, o^2=Z^4*u 4 → ∀ i,
    Source.core m Z (innerInput (m 30) Z u) o i=odd o i*Z^deepOrder i*atPoint s.inner γ u Z i

omit [CharZero E] in
theorem odd_ne {o : E} (h : o≠0) (i : Fin 11) : odd o i≠0 := by
  unfold odd
  split_ifs
  · exact one_ne_zero
  · exact h

omit [CharZero E] in
theorem inner_coordinates {Z y : E} {x u : Column E}
    (rep : Pair.down secondWeight (translate y Z x) Z u) :
    x=innerInput y Z u := by
  funext j
  fin_cases j
  · have h : x 0-3*Z*y/8=Z^4*u 0 := rep 0
    exact sub_eq_iff_eq_add'.mp h
  · exact rep 1
  · exact rep 2
  · exact rep 3
  · exact rep 4
  · exact rep 5
  · have h : x 6-Z*y/16=Z^4*u 6 := rep 6
    exact sub_eq_iff_eq_add'.mp h
  · exact rep 7
  · exact rep 8
  · exact rep 9
  · exact rep 10

omit [CharZero E] in
theorem nonzero_factors {o Z : E} (ho : o≠0) (hz : Z≠0) (k : Fin 11 → ℕ)
    {x y : Column E} (eq : ∀ i, x i=odd o i*Z^k i*y i) : x=0 ↔ ∀ i, y i=0 := by
  constructor
  · intro h i
    apply (mul_eq_zero_iff_left (mul_ne_zero (odd_ne ho i) (pow_ne_zero _ hz))).mp
    rw [←eq,h]
    rfl
  · intro h
    funext i
    rw [eq,h,mul_zero]
    rfl

variable {s : Pair K} {ι : K⟦X⟧ →+* E} {ν : Valuation E Γ} {y : AffineB.Labels E}
    {φ : R →+* E} {f : R →+* κ} {g : K →+* R}

theorem Tables.identifies [IsAlgClosed E] (hi : Function.Injective ι)
    (t : Tables s (ι.comp PowerSeries.C) (Source.ratios y (s.packet.direction ι))) :
    s.Identifies ι y := by
  have hh := s.packet.direction_ne ι hi
  refine ⟨t.label,?_,?_⟩
  · intro Z a hz he hw rel u rep
    obtain ⟨o,ho,osq,eq⟩ := Source.take_root y hh hz a he hw rel
    have x : Source.unpack a=outerInput Z u := funext rep
    have h : a.V=Z^4*u 4 := rep 4
    rw [eq,x]
    exact nonzero_factors ho hz order (t.outer Z u o (osq.trans h))
  · intro Z a hz he hw rel u rep
    obtain ⟨o,ho,osq,eq⟩ := Source.take_root y hh hz a he hw rel
    have x : Source.unpack a=innerInput (y 30) Z u := inner_coordinates rep
    have h : a.V=Z^4*u 4 := rep 4
    rw [eq,x]
    exact nonzero_factors ho hz deepOrder (t.inner Z u o (osq.trans h))

variable [IsAlgClosed K] [IsAlgClosed E] [IsAlgClosed κ] [Algebra ℚ R]

theorem Tables.exhaustion (hi : Function.Injective ι) (v : Pair.Place ι ν φ f g)
    (face : Faces s (ι.comp PowerSeries.C))
    (t : Tables s (ι.comp PowerSeries.C) (Source.ratios y (s.packet.direction ι))) :
    Function.Bijective (s.packet.decodedPoint ι ν y hi v.small
      (Branches.centered_packet s.curves _ s.hv 0) (s.forward ι y hi (t.identifies hi))) :=
  s.exhaustive y hi v (t.identifies hi) (face.limits v (t.identifies hi))

theorem Tables.ordered (hi : Function.Injective ι) (v : Pair.Place ι ν φ f g)
    (face : Faces s (ι.comp PowerSeries.C))
    (t : Tables s (ι.comp PowerSeries.C) (Source.ratios y (s.packet.direction ι)))
    (F : Polynomial E) (hf : F.coeff 32≠0) (hy : AlgebraicIndependent ℚ y)
    (he : NormalB.normalized F=NormalB.target y) (h29 : y 29=s.packet.direction ι) :
    Nat.card (s.packet.Points ι ν y)=36 ∧ Nat.card (OrderedCenter ν (y 29) F hf y hy he)=12 :=
  face.ordered hi v (t.identifies hi) F hf hy he h29

#print axioms Tables.identifies
#print axioms Tables.exhaustion
#print axioms Tables.ordered
end
end MF25.ReflectionSixthPacket.Lift.Poly
