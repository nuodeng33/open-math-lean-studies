import FirstPeakHeadTable
import FirstPeakTransport

/-! Certify the one monic section with an arbitrary free P₁₁. This
calculation is over the original residue field and does not select
a distinguished root of the quadratic equation for the prefix. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Head
open Polynomial OrderedB BRowBridge
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Source
open MF25.ReflectionSixthPacket.Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 2550000
set_option maxRecDepth 34000

variable {K : Type} [Field K] [CharZero K] (x : ℕ → K)
def word (w : RowInput K) (p : K) : ℕ → K
  | 1 => w.a
  | 2 => w.b
  | 3 => w.d
  | 4 => w.f
  | 5 => w.g
  | 6 => p
  | _ => 0

theorem zero_read : Z.read x=0 := rfl

theorem var_read {i : ℕ} (hi : i<42) : (u i).read x=x (i+1) := by
  change value x (atom i 0)=_
  rw [value_atom _ hi (by decide),pow_zero,one_mul]

theorem target : poly x Y=(X:K[X])^32 := by
  have hz : value x []=0 := rfl
  have ho : value x [(0,1)]=1 := (value_const x 1).trans (map_one _)
  simp only [poly,Y,List.map_cons,List.map_nil,slotPoly,hz,ho,map_zero,map_one,zero_mul,
    zero_add,add_zero]
  ring

variable (hx : x 0^(0+1)=0)
include hx

theorem v_eq : vOf (poly x Y) (poly x T)=poly x V := by
  rw [vOf,(division x hx (by decide) topT okT okM div0).1,
    (division x hx (by decide) topT okT okV div1).1]

theorem w_eq : wOf (poly x Y) (poly x T)=poly x W := by
  rw [wOf,v_eq x hx,(division x hx (by decide) topV okV okW div2).1]

theorem readL (j : ℕ) : (L j).read x=(lOf (poly x Y) (poly x T)).coeff j := by
  rw [lOf,v_eq x hx,(division x hx (by decide) topV okV okW div2).2]
  exact value_diff x hx _ okV okW j

theorem readP (j : ℕ) : (P j).read x=(pOf (poly x Y) (poly x T)).coeff j := by
  rw [pOf,(division x hx (by decide) topT okT okM div0).1,
    (division x hx (by decide) topT okT okV div1).2]
  exact value_diff x hx _ okT okV j


variable (w : RowInput K) (p : K)
omit hx
omit [CharZero K] in
theorem word_zero : word w p 0^(0+1)=0 := by change (0:K)^(0+1)=0;simp

theorem matching :
    let y := word w p
    prefixT (poly y Y) w p=poly y T := by
  let y := word w p
  have hy := word_zero w p
  have z (p : Expr) (hp : Expr.agrees 0 p Z=true) : p.read y=0 :=
    (Expr.eq_of_agrees y hy hp).trans (zero_read _)
  have b (p : Expr) (i : ℕ) (hi : i<42) (hp : Expr.agrees 0 p (u i)=true) :
      p.read y=y (i+1) := (Expr.eq_of_agrees y hy hp).trans (var_read _ hi)
  refine free_eq (centered y (by decide) topY) w p
    ⟨centered y (by decide) topT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←slot_read]; exact b (slot T 10) 0 (by decide) (by decide +kernel)
  · rw [←slot_read]; exact b (slot T 9) 1 (by decide) (by decide +kernel)
  · rw [←slot_read]; exact b (slot T 8) 2 (by decide) (by decide +kernel)
  · rw [←slot_read]; exact z (slot T 4) (by decide +kernel)
  · rw [←slot_read]; exact z (slot T 0) (by decide +kernel)
  · rw [←readL y hy]; exact z (L 7) (by decide +kernel)
  · rw [←readL y hy]; exact b (L 6) 3 (by decide) (by decide +kernel)
  · rw [←readL y hy]; exact b (L 5) 4 (by decide) (by decide +kernel)
  · rw [←readP y hy]; exact b (P 11) 5 (by decide) (by decide +kernel)
  · rw [←readP y hy]; exact z (P 10) (by decide +kernel)
  · rw [←readP y hy,v_eq y hy,←slot_read]
    have e : (u 5).read y=p := var_read y (by decide : 5<42)
    have q := Expr.eq_of_agrees y hy (by decide +kernel :
      Expr.agrees 0 (P 9) (slot V 6*u 5)=true)
    rw [Expr.read_mul,e] at q
    exact q

theorem actual_V :
    (trial (X^32) w p).V=poly (word w p) V := by
  let y := word w p
  change vOf (X^32) (prefixT (X^32) w p)=_
  rw [←target y,matching]
  exact v_eq y (word_zero w p)

theorem actual_W :
    (trial (X^32) w p).W=poly (word w p) W := by
  let y := word w p
  change wOf (X^32) (prefixT (X^32) w p)=_
  rw [←target y,matching]
  exact w_eq y (word_zero w p)

theorem actual_L (j : ℕ) :
    (L j).read (word w p)=(trial (X^32) w p).L.coeff j := by
  let y := word w p
  change _=(lOf (X^32) (prefixT (X^32) w p)).coeff j
  rw [←target y,matching]
  exact readL y (word_zero w p) _

theorem actual_P (j : ℕ) :
    (P j).read (word w p)=(pOf (X^32) (prefixT (X^32) w p)).coeff j := by
  let y := word w p
  rw [←target y,matching]
  exact readP y (word_zero w p) _

#print axioms matching
#print axioms actual_V
#print axioms actual_W
#print axioms actual_L
#print axioms actual_P
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Head
