import FirstPeakOcticLabelsActual
import FirstPeakOcticLabelsGap
import FirstPeakOcticLabelsMixed
import FirstPeakLayerCapture
import FirstPeakOcticJetQuarticSizes

/-! Factor the exact surviving powers in the two high coefficients of the first pencil. Only the second combination gains the extra fourth power. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
open Polynomial
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 42000

namespace Exact
open OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet

open Jet.InverseX (h0 h1)
variable {K : Type} [Field K] [CharZero K]
    {Y₀ : K[X]} {w : RowInput K} {τ ρ : K} {v : Fin 31 → K}

def scaled (v : Fin 31 → K) (τ ρ : K) (i : Fin 31) :=
  ρ^(32-i.val)*(τ^(i.val%2)*v i)

theorem exact_phi (v : Fin 31 → K) (τ ρ a b : K) :
    rawPH (scaled v τ ρ) (ρ^2*a) (τ*ρ^3*b)=τ*ρ^9*firstPhi v τ a b := by
  norm_num [rawPH,scaled,firstPhi,m27]
  ring

theorem exact_psi (v : Fin 31 → K) (τ ρ a b : K) :
    rawPS (scaled v τ ρ) (ρ^2*a) (τ*ρ^3*b)=τ*ρ^9*(ρ^4*firstPsi v τ a b) := by
  norm_num [rawPS,scaled,firstPsi,m27]
  ring

def even (Y₀ : K[X]) (w : RowInput K) (ρ : K) := Force.evenHead Y₀ w/ρ^2
def odd (Y₀ : K[X]) (w : RowInput K) (τ ρ : K) := Force.oddHead Y₀ w/(τ*ρ^3)

theorem rescaled (hy : Centered Y₀ 32) (hd : w.d=1) (tn : τ≠0) (rn : ρ≠0)
    (eq : entries Y₀=scaled v τ ρ) :
    let a := even Y₀ w ρ
    let b := odd Y₀ w τ ρ
    h1 Y₀ w+Force.valueH Y₀ w=τ*ρ^9*firstPhi v τ a b ∧
    h0 Y₀ w-2*h1 Y₀ w-Force.valueH Y₀ w-2*w.f*w.g/3=τ*ρ^9*(ρ^4*firstPsi v τ a b) := by
  intro a b
  have h := equation hy hd
  dsimp only at h
  have u : ρ^2*a=Force.evenHead Y₀ w := mul_div_cancel₀ _ (pow_ne_zero 2 rn)
  have s : τ*ρ^3*b=Force.oddHead Y₀ w := mul_div_cancel₀ _ (mul_ne_zero tn (pow_ne_zero 3 rn))
  rw [eq] at h
  rw [←exact_phi,←exact_psi,u,s]
  exact h

theorem mixed_formula (tn : τ≠0) (rn : ρ≠0) (eq : entries Y₀=scaled v τ ρ) :
    Force.valueH Y₀ w/(τ*ρ^5)=120*even Y₀ w ρ*odd Y₀ w τ ρ+m27 v := by
  have u : Force.signal Y₀=τ*ρ^5*m27 v := by
    change entries Y₀ 27-7*entries Y₀ 29*entries Y₀ 30/8=_
    rw [eq]
    norm_num [scaled,m27]
    ring
  rw [Force.valueH,u,even,odd]
  field_simp

#print axioms exact_phi
#print axioms exact_psi
#print axioms rescaled
#print axioms mixed_formula
end Exact
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label

/-! The even direction at the original place has the same degree as the thirtieth label. Thus it descends to the original odd extension whenever its quotient is integral. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
open Polynomial
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 42000

open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}
    (h : Passage A.valuation (original K σ) ρ)
    (hs : supports A.valuation q σ)

omit [CharZero K] in
theorem seen {u : K} {t : peakK q} (s : reads A u (restrictResidue hs t)) :
    Sees A (restrictResidue hs) u t := by
  let r := liftTo A u s.1
  exact ⟨r,rfl,(red_of r).symm.trans s.2⟩

include h in
theorem labels_exact :
    Exact.entries (targetAt (original K σ) ρ)=Exact.scaled (constants K) (parameter K) ρ := by
  funext i
  rw [Exact.entries,h.coefficient]
  change ρ^(32-i.val)*(constants K i * (parameter K)^(i.val%2)) =
    ρ^(32-i.val)*((parameter K)^(i.val%2)*constants K i)
  rw [mul_comm (constants K i)]

include h hs in
theorem source_even :
    let Y := targetAt (original K σ) ρ
    let w := inputAt (original K σ) ρ
    A.valuation (Exact.even Y w ρ)≤1 → ∃ x, Sees A (restrictResidue hs) (Exact.even Y w ρ) x := by
  intro Y w l
  let z := coordinate 0-3*baseEmbedding familyOne familyOne_injective (C (vars 31 30))/8
  have y : Y.coeff 30=ρ^2*constants K 30 := by
    have k := congrFun (labels_exact h) 30
    norm_num [Exact.entries,Exact.scaled] at k
    exact k
  have m : w.a=ρ^2*σ (coordinate 0) := source_grade σ ρ 0
  have e : Exact.even Y w ρ=σ z := by
    rw [Exact.even,Force.evenHead,m,y]
    unfold z
    rw [map_sub,map_div₀,map_mul,map_ofNat,map_ofNat,
      on_base K familyOne familyOne_injective σ]
    change (ρ^2*σ (coordinate 0)-3*(ρ^2*constants K 30)/8)/ρ^2=
      σ (coordinate 0)-3*constants K 30/8
    field_simp [h.nz]
  obtain ⟨x,k⟩ := captures hs z (e ▸ l)
  rw [e] at l ⊢
  exact ⟨x,seen hs ⟨l,k.symm⟩⟩

#print axioms seen
#print axioms labels_exact
#print axioms source_even
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label

/-! The strict deep coefficient inequality at the original retained odd place. All terms are pulled back from the two exact coefficients in the quadratic high equation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
open Polynomial
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 42000

open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Jet Jet.QuarticPole
open Jet.InverseX (h0 h1)
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}
    (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (hf : Odd (firstInertia q)) (hq : retainedAway q)
    (e : Eighth A (original K σ) ρ)
include hc hs hf hq e

theorem strict_gap
    (deep : Deep A (targetAt (original K σ) ρ) (inputAt (original K σ) ρ) ρ) :
    let Y := targetAt (original K σ) ρ
    let w := inputAt (original K σ) ρ
    A.valuation (h0 Y w-2*h1 Y w-Force.valueH Y w-2*w.f*w.g/3)<
      A.valuation (h1 Y w+Force.valueH Y w) := by
  intro Y w
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  let φ := restrictResidue hs
  let τ := parameter K
  let U := Exact.even Y w ρ
  let V := Exact.odd Y w τ ρ
  have h := e.passage
  have p := Force.original_powers hc h
  obtain ⟨_,a,b,x,f,i,r⟩ := deep
  have s := selected_basis f p
  obtain ⟨ea,eb,en,small⟩ := far_sizes s i r
  change v (Force.evenHead Y w)=v a at ea
  change v (Force.oddHead Y w)=v b at eb
  change v (Force.signal Y)=v a*v b at en
  change v (Force.valueH Y w)<v a*v b at small
  have eq := labels_exact h
  have size : v (τ*ρ^5)=v a*v b := by
    have t : v (Y.coeff 29)=v ρ^3*v τ := Direction.odd_value h hc 29 (by decide)
    have u : v (Force.signal Y)=v (Y.coeff 29)*v ρ^2 := p.lower
    rw [←en]
    change v (τ*ρ^5)=v (Force.signal Y)
    rw [u,t,map_mul,map_pow,mul_comm (v ρ ^ 3),mul_assoc,←pow_add]
  have m0 : U*V=Force.evenHead Y w*Force.oddHead Y w/(τ*ρ^5) := by
    unfold U V Exact.even Exact.odd
    rw [div_mul_div_comm,show ρ^2*(τ*ρ^3)=τ*ρ^5 by ring]
  have m1 : v (U*V)≤1 := by
    rw [m0,map_div₀,size,map_mul,ea,eb,div_self (mul_pos s.sizes.up s.sizes.vp).ne']
  have m2 : v (120*U*V+m27 (constants K))<1 := by
    have m := Exact.mixed_formula (w:=w) (parameter_ne K) h.nz eq
    change Force.valueH Y w/(τ*ρ^5)=120*U*V+m27 (constants K) at m
    rw [←m,map_div₀,size,div_lt_one₀ (mul_pos s.sizes.up s.sizes.vp)]
    exact small
  have labels (j : Fin 31) : Sees A φ (constants K j) (peakY q j) :=
    seen hs (FiniteLayer.physical_read hs j)
  obtain ⟨ind,odd⟩ := odd_labels q hf
  have frame : Context A φ (peakY q) (constants K) τ U V :=
    ⟨ind,odd,labels,see_mixed labels m1 m2,hc.small,source_even h hs⟩
  have μ : v (ρ^4)<1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le h.small (by decide)
  have low : v (ρ^4*U^2)<1 := by
    rw [show ρ^4*U^2=(Force.evenHead Y w)^2 by unfold U Exact.even;field_simp [h.nz],
      map_pow,ea]
    exact pow_lt_one₀ zero_le s.sizes.u (by decide)
  have right_max : right v Y w=v b := by
    apply le_antisymm f.odd
    exact eb.ge.trans (le_max_left _ _)
  have gap : v (τ*V)≠1 := by
    intro u
    apply separate hs hq h e.d
    have t : τ*V=Force.oddHead Y w/ρ^3 := by
      unfold V Exact.odd τ
      field_simp [parameter_ne K]
    rw [t,map_div₀,map_pow,eb,div_eq_one_iff_eq (pow_ne_zero 3 (v.ne_zero_iff.mpr h.nz))] at u
    exact right_max.trans u
  have g := first_gap frame μ low gap
  have r0 := Exact.rescaled (w:=w) (h.model hc).center e.d (parameter_ne K) h.nz eq
  change h1 Y w+Force.valueH Y w=τ*ρ^9*firstPhi (constants K) τ U V ∧
    h0 Y w-2*h1 Y w-Force.valueH Y w-2*w.f*w.g/3=τ*ρ^9*(ρ^4*firstPsi (constants K) τ U V) at r0
  rw [r0.1,r0.2,map_mul,map_mul _ (τ*ρ^9)]
  exact mul_lt_mul_of_pos_left g (v.pos_iff.mpr (mul_ne_zero (parameter_ne K)
    (pow_ne_zero 9 h.nz)))

#print axioms strict_gap
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
