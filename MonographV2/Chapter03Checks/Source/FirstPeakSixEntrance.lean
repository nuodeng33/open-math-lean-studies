import FirstPeakSixPoleRows
import FirstPeakSixColumn
import FirstPeakSixPolarProjection
import FirstPeakSixPoleStep03
import FirstPeakSixWord
import FirstPeakScalar

/-! Lift the five odd and two even residue conditions into the exact integral elimination. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Integer SixPole
namespace Polar
variable {K : Type} [Field K] [CharZero K] (x : ℕ → K)

theorem known (hx : x 0=0) (h : Rows x) : Known x pool0 := by
  obtain ⟨h11,h10,h9,h7,h6,h5,h3⟩ := h
  have e : x 0^(0+1)=0 := by rw [pow_one,hx]
  intro p hp
  refine ⟨List.all_eq_true.mp seeds p hp,?_⟩
  simp only [pool0,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact integer_even x e 648 6 (p:=low6) (by decide +kernel) h6
  · exact integer_even x e 648 5 (p:=low6) (by decide +kernel) h6
  · exact integer_even x e 648 4 (p:=low6) (by decide +kernel) h6
  · exact integer_even x e 648 6 (p:=low10) (by decide +kernel) h10
  · exact integer_even x e 648 5 (p:=low10) (by decide +kernel) h10
  · exact integer_even x e 648 4 (p:=low10) (by decide +kernel) h10
  · exact integer_odd x 648 (p:=low3) (by decide +kernel) h3
  · exact integer_odd x 648 (p:=low5) (by decide +kernel) h5
  · exact integer_odd x 648 (p:=low7) (by decide +kernel) h7
  · exact integer_odd x 648 (p:=low9) (by decide +kernel) h9
  · exact integer_odd x 648 (p:=low11) (by decide +kernel) h11

#print axioms known
end Polar
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Read the six consequences of the pole-direction reduction with the original, arbitrary unit F. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Source.Calc SixPole
namespace Polar
variable {K : Type} [Field K] [CharZero K] (x : ℕ → K)

theorem eliminate (hx : x 0=0) (hf : x 8≠0) (h : Rows x) :
    x 5=0 ∧ x 7=0 ∧ x 4*x 6=0 ∧ x 3*x 6=0 ∧ x 1*x 6=0 ∧
      (27*x 2-2*x 8^2)*x 6=0 := by
  obtain ⟨a,b,c,d,e,f⟩ := conclude x hf (known x hx h)
  have q : x 0^(0+1)=0 := by rw [pow_one,hx]
  have u := extract x q p169 (letter 4) (by decide +kernel) a
  have r := extract x q p170 (letter 6) (by decide +kernel) b
  have m := extract x q p171 (letter 3*letter 5) (by decide +kernel) c
  have s := extract x q p172 (letter 2*letter 5) (by decide +kernel) d
  have t := extract x q p173 (letter 0*letter 5) (by decide +kernel) e
  have z := extract x q p174 ((num 27*letter 1-num 2*(letter 7*letter 7))*letter 5)
    (by decide +kernel) f
  simp only [Expr.read_mul,Expr.read_sub,num_read,map_ofNat,letter_read x (by decide : 0<42),
    letter_read x (by decide : 1<42),letter_read x (by decide : 2<42),
    letter_read x (by decide : 3<42),letter_read x (by decide : 4<42),
    letter_read x (by decide : 5<42),letter_read x (by decide : 6<42),
    letter_read x (by decide : 7<42)] at u r m s t z
  rw [sq]
  exact ⟨u,r,m,s,t,z⟩

theorem classify {u p : K} {w : RowInput K} (hl : limit true u w 0 p)
    (ha : w.a=0) (hf : w.f≠0)
    (h : u≠0 ∨ w.b≠0 ∨ w.g≠0 ∨ p≠0 ∨ w.r≠0) :
    w.g≠0 ∧ u=0 ∧ w.b=0 ∧ p=0 ∧ w.r=0 ∧ w.d=0 ∧ w.s=0 ∧ w.t=0 ∧ 27*w.c=2*w.f^2 := by
  obtain ⟨hp,hb,hr⟩ := polar_word hl ha hf
  have v : u=0 ∧ w.r=0 ∧ w.d*w.g=0 ∧ w.s*w.g=0 ∧ w.t*w.g=0 ∧
      (27*w.c-2*w.f^2)*w.g=0 := eliminate (word u w.g w) rfl hf hr
  obtain ⟨a,b,c,d,e,f⟩ := v
  rw [a,mul_zero] at hb
  have g := (h.resolve_left (not_not.mpr a)).resolve_left (not_not.mpr hb)
  have hg : w.g≠0 := g.resolve_right (by simp [hp,b])
  exact ⟨hg,a,hb,hp,b,(mul_eq_zero.mp c).resolve_right hg,(mul_eq_zero.mp d).resolve_right hg,
    (mul_eq_zero.mp e).resolve_right hg,sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right hg)⟩

#print axioms eliminate
#print axioms classify
end Polar
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! The largest odd slot is G on the reciprocal chart. Every inequality of the sixth packet is read on the given field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Tail
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K} {o : K} (h : Model A.valuation Y w)
    (m : Scale A.valuation Y w o) (hc : CenteredAtZero A.valuation)
include hc in
theorem constant_slot (hf : A.valuation w.f=1)
    (hc0 : A.valuation w.c≤1) (eq : 27*red A w.c=2*(red A w.f)^2) :
    A.valuation (w.c/w.f^2-2/27)<1 := by
  have n : reads A (27:K) 27 := by
    have e := read_scalar (27:A)
    change reads A (A.subtype 27) (residue A 27) at e
    rw [map_ofNat,map_ofNat] at e
    exact e
  have f := reads.of_le hf.le
  have e := (n.mul (reads.of_le hc0)).sub (f.mul f).twice
  rw [sq] at eq
  rw [eq,sub_self] at e
  have r := (red_vanish e.1).mp e.2
  have u : A.valuation (27:K)=1 := by simpa using hc.integer_unit 27 (by decide)
  have nz := A.valuation.ne_zero_iff.mp (hf.trans_ne one_ne_zero)
  rw [show w.c/w.f^2-2/27=(27*w.c-2*(w.f*w.f))/(27*w.f^2) by field_simp <;> ring,
    map_div₀,map_mul A.valuation 27 (w.f^2),map_pow,u,hf,one_pow,one_mul,div_one]
  exact r

include h m hc in
theorem entrance (ha : A.valuation w.a<1) (hf : A.valuation w.f=1)
    (hg : A.valuation w.g<1) (ht : A.valuation w.t≤1) (hc0 : A.valuation w.c≤1)
    (hx : 1<A.valuation w.x) :
    Entrance A.valuation (Y.coeff 29) (Chart.attach Y w) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  have hs := (h.low_integral hc ht (.inr (.inl hf))).1
  have x : A.valuation w.x⁻¹<1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans hx)).mpr hx
  have xn := A.valuation.ne_zero_iff.mp (zero_lt_one.trans hx).ne'
  have lim := lift_limit m h hc ha hf ht hs hc0 true w.x⁻¹ x.le (inv_mul_cancel₀ xn)
  rw [(red_vanish x.le).mpr x] at lim
  have un : red A w.f≠0 := fun z => ((red_vanish h.f).mp z).ne hf
  obtain ⟨gn,a,b,p,r,d,s,t,c⟩ := Polar.classify lim rfl un (active m)
  obtain ⟨by29,bb,bg,bp,br⟩ := sizes m
  have vu : A.valuation (w.g/o)=1 := unit_read (reads.of_le bg) gn
  have ov := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr m.nz)
  rw [map_div₀,div_eq_one_iff_eq ov.ne'] at vu
  have small (k : K) (q : A.valuation (k/o)≤1) (z : red A (k/o)=0) :
      A.valuation k<A.valuation w.g := by
    have u := (red_vanish q).mp z
    rw [map_div₀,div_lt_one₀ ov] at u
    exact u.trans_eq vu.symm
  exact ⟨A.valuation.ne_zero_iff.mp (vu.trans_ne ov.ne'),ha,small _ bb b,
    (red_vanish h.d).mp d,(red_vanish hs).mp s,hg,hx,(red_vanish ht).mp t,
    small _ bp p,constant_slot hc hf hc0 c,small _ br r,small _ by29 a⟩

#print axioms constant_slot
#print axioms entrance
end Direction

open Tail
theorem Passage.packet_of_polar_sixth {K : Type} [Field K] [CharZero K]
    [Algebra PencilField K] [IsAlgClosed K] {A : ValuationSubring K}
    {x : AffineB.Fiber (target K dst₁)} {ρ : K} (h : Passage A.valuation x ρ)
    (hc : CenteredAtZero A.valuation)
    (a : A.valuation (inputAt x ρ).a<1) (b : A.valuation (inputAt x ρ).b<1)
    (g : A.valuation (inputAt x ρ).g<1) (f : A.valuation (inputAt x ρ).f=1)
    (t : A.valuation (inputAt x ρ).t≤1) (c : A.valuation (inputAt x ρ).c≤1)
    (e : 1<A.valuation (inputAt x ρ).x) :
    packet A.valuation x := by
  obtain ⟨o,m⟩ := Direction.actual_scale h hc a b g f t c
  have z := Direction.entrance (h.model hc) m hc a f g t c e
  rw [show (targetAt x ρ).coeff 29=ρ^3*target K dst₁ 29 from h.coefficient 29] at z
  exact h.packet_of_entrance f z

#print axioms Passage.packet_of_polar_sixth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
