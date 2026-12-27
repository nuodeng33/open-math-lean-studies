import FirstPeakOcticJetQuarticIncoming
import FirstPeakOcticJetVerticalRegularHigh

/-! When the scaled mixed coefficient is nonzero the half-difference is integral. The independent quotient may still have a pole. Its homogeneous coordinates solve all three remaining high equations. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace QuarticPole
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired

open InverseX (η)
variable {K : Type} [Field K] {A : ValuationSubring K}
    {y : K[X]} {w : RowInput K} {ρ a b x : K}

theorem high_descent {q : Point K} {u d : K} (g : Integral A q)
    (hu : A.valuation u≤1) (hd : A.valuation d≤1)
    (h : ∀ i : Fin 11, i.val<4 → A.valuation (wall (Paired.atU q u d) i)<1)
    (i : Fin 11) (hi : i.val<4) :
    wall (Paired.atU (reduce A q) (red A u) (red A d)) i=0 := by
  let t := Paired.atU q u d
  have fit : Integral A t :=
    ⟨g.ix,g.it,g.ic,hd,hu,g.ia,g.iF,g.iS,g.ib,g.ig,g.ir,g.iN,g.iP,g.iQ,g.iL,g.iZ⟩
  have e : residue A (wall (integralPoint t fit) i)=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    change A.valuation (A.subtype (wall (integralPoint t fit) i))<1
    rw [wall_map,up]
    exact h _ hi
  rw [wall_map,down] at e
  exact e

variable [CharZero K] [Algebra PencilField K]
theorem high_quotient (hc : CenteredAtZero A.valuation) (m : Model A.valuation y w)
    (f : Basis A y w ρ a b) (hd : w.d=1) (i : Incoming A y w a b x)
    (seen : 120*(reduce A (view y w a b x)).a*(reduce A (view y w a b x)).b+
        (reduce A (view y w a b x)).n≠0 → A.valuation w.x≤1) :
    Highest (reduce A (view y w a b x)) (red A (η y w/(a*b))) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  let q := view y w a b x
  intro h p b0 l j
  have hx := seen h
  obtain ⟨u,d,hu,hv,k,_,_,r⟩ := PoleC.high_samples hc f m hd hx
  have active : red A d≠0 ∨ red A u≠0 := by
    rcases k with a|a
    · exact .inl (fun z => a.ge.not_gt ((red_vanish hv).mp z))
    exact .inr (fun z => a.ge.not_gt ((red_vanish hu).mp z))
  have vs (e : Fin 11) (eh : e.val<4) : v (wall (Paired.atU q u d) e)<1 := by
    rw [wall_high _ _ eh,map_mul,show v 54=1 by simpa only [Nat.cast_ofNat] using hc.integer_unit 54 (by decide),
      one_mul]
    have eq : raw (Paired.atU q u d) e=raw (Paired.atU (PoleC.pin y w a b) u d) e := by
      unfold q
      rw [i.representative hx]
      have vt : Paired.atU (view y w a b w.x) u d =
          {Paired.atU (PoleC.pin y w a b) u d with t:=0} := rfl
      rw [vt]
      exact PoleC.high_raw_zero_t _ e eh
    rw [eq]
    exact r e eh
  have t := high_descent i.fit hu hv vs
  have g := Highest.from_rows (red A u) (red A d) active i.equation
    (t 1 (by decide)) (t 2 (by decide)) (t 3 (by decide))
  exact g h p b0 l j

#print axioms high_descent
#print axioms high_quotient
end QuarticPole
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! The two finite constant regimes when t has a pole are impossible. If c grows faster than t squared, both companions survive and all forcing columns vanish. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace QuarticPole
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired

variable {K : Type} [Field K] [CharZero K]
    {q : Point K} {d j : K}

theorem short_exit (a : Oriented q) (h : Incident q j) (r : FaceRows q 0 1 1 d j) : False := by
  rcases a with ⟨l,x⟩|⟨p,b,g,x⟩
  · exact FaceRows.short x l r h
  exact FaceRows.short x rfl (r.swap p b g) (h.swap p b)

theorem tall_exit (a : Oriented q) (h : Incident q j) (k : Highest q j)
    (n : d≠0) (r : FaceRows q 1 0 1 d j) : False := by
  rcases a with ⟨l,x⟩|⟨p,b,g,x⟩
  · exact FaceRows.tall x l r h n k
  exact FaceRows.tall x rfl (r.swap p b g) (h.swap p b) n (k.swap p b)

def FarLimit (q : Point K) (j : K) : Prop :=
  q.b≠0 ∧ q.a≠0 ∧ q.f=0 ∧ q.g=0 ∧ q.r=0 ∧ q.s=0 ∧ j=0 ∧
    q.P=0 ∧ q.Q=0 ∧ q.L=0 ∧ q.n= -120*q.a*q.b

theorem far_limit (a : Oriented q) (r : FaceRows q 1 0 0 1 j) : FarLimit q j := by
  rcases a with ⟨l,x⟩|⟨p,b,g,x⟩
  · obtain ⟨u,v,f,h,r0,s,j0,p,y,n⟩ := FaceRows.far x l r
    exact ⟨u,v,f,h,r0,s,j0,p,y,l,n⟩
  obtain ⟨u,v,f,h,r0,s,j0,l,_,n⟩ := FaceRows.far x rfl (r.swap p b g)
  refine ⟨v,u,h,f,s,r0,j0,p,b,l,?_⟩
  simp only [mirror] at n
  linear_combination n

variable [Algebra PencilField K] {A : ValuationSubring K} {w : RowInput K} {y : K[X]}
    {ρ a b : K} (hc : CenteredAtZero A.valuation)
    (source : ∀ i : Fin 31, y.coeff i.val=ρ^(32-i.val)*target K dst₁ i)
    (p : Force.Powers A y ρ) (m : Model A.valuation y w)
    (hd : w.d=1) (ht : 1<A.valuation w.t)

include hc source p m hd ht
theorem short_impossible (e : Selected A y (shifted w w.t⁻¹) ρ a b)
    (h : A.valuation (w.t⁻¹*w.c)≤1) : False := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  let W := shifted w w.t⁻¹
  have small : v w.t⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ ht
  have zero : (secS y W).coeff 7=0 := by
    have j : (secS y w).coeff 7=0 := congrFun m.solve 0
    rw [high_eq_seven m.center] at j ⊢
    exact j
  obtain ⟨x,i,_⟩ := incoming hc source p e m.center hd zero
  have r := specialize hc m (selected_basis e p) hd small.le (map_one v).le (map_one v).le h
    (by ring) (by rw [mul_one,inv_mul_cancel₀ (v.pos_iff.mp (zero_lt_one.trans ht))]) i.bound x i.fit
  rw [(red_vanish small.le).mpr small,red_one] at r
  exact short_exit i.axes i.equation r

#print axioms short_exit
#print axioms tall_exit
#print axioms far_limit
#print axioms short_impossible
end QuarticPole
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! A pole in the fourth slot leaves two possible relative scales for the constant. For the larger scale we retain the actual normalized direction, its representatives and the mixed equation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace QuarticPole
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired

open InverseX (η)
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {w : RowInput K} {y : K[X]} {ρ a b k d : K}
    (hc : CenteredAtZero A.valuation)
    (source : ∀ i : Fin 31, y.coeff i.val=ρ^(32-i.val)*target K dst₁ i)
    (p : Force.Powers A y ρ) (m : Model A.valuation y w)
    (hd : w.d=1) (ht : 1<A.valuation w.t)
    (e : Selected A y w ρ a b)
include hc source p m hd ht e

theorem tall (hk : A.valuation k≤1) (dd : A.valuation d≤1) (eq : k*w.c*(w.t⁻¹)^2=d) :
    ∃ x, Incoming A y w a b x ∧ Highest (reduce A (view y w a b x)) (red A (η y w/(a*b))) ∧
      FaceRows (reduce A (view y w a b x)) 1 0 (red A k) (red A d) (red A (η y w/(a*b))) := by
  let v := A.valuation
  have small : v w.t⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ ht
  obtain ⟨x,i,h⟩ := incoming hc source p e m.center hd (congrFun m.solve 0)
  have f := selected_basis e p
  have same : shifted w 1=w := by simp [shifted]
  have f' : Basis A y (shifted w 1) ρ a b := by rw [same];exact f
  have g : Integral A (view y (shifted w 1) a b x) := by rw [same];exact i.fit
  have r := specialize hc m f' hd (map_one v).le small.le hk dd (by rw [mul_one,eq])
    (by rw [one_mul,inv_mul_cancel₀ (v.pos_iff.mp (zero_lt_one.trans ht))]) i.bound x g
  rw [same,(red_vanish small.le).mpr small,red_one] at r
  exact ⟨x,i,high_quotient hc m f hd i h,r⟩

theorem tall_impossible (h : A.valuation ((w.t⁻¹)^2*w.c)=1) : False := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨_,i,g,r⟩ := tall hc source p m hd ht e (map_one _).le h.le (by ring)
  rw [red_one] at r
  exact tall_exit i.axes i.equation g (fun t => h.ge.not_gt ((red_vanish h.le).mp t)) r

theorem far (h : 1<A.valuation ((w.t⁻¹)^2*w.c)) :
    ∃ x, Incoming A y w a b x ∧ FarLimit (reduce A (view y w a b x)) (red A (η y w/(a*b))) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  let D := (w.t⁻¹)^2*w.c
  have p0 := v.pos_iff.mp (zero_lt_one.trans h)
  have u : v D⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ h
  obtain ⟨x,i,_,r⟩ := tall hc source p m hd ht e u.le (map_one _).le
    (by rw [mul_assoc,mul_comm w.c,inv_mul_cancel₀ p0])
  rw [red_one,(red_vanish u.le).mpr u] at r
  exact ⟨x,i,far_limit i.axes r⟩

#print axioms tall
#print axioms tall_impossible
#print axioms far
end QuarticPole
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
