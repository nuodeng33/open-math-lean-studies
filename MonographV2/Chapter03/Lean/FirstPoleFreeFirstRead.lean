import FirstPoleFreeDef
import FirstPoleFreeDouble
import FirstPoleWideCounts

/-! Read the three relevant coefficients of the first reciprocal term. They retain the degree-three correction coming from the last target. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Linear

def firstRest (V W L P : K[X]) :=
  wbar V W*(L+freeQuot V P)-firstQuot W L*V

theorem first_slots (V W L P : K[X]) :
    let M := firstRest V W L P
    let a := V.coeff 6
    let b := V.coeff 5
    let k := W.coeff 2
    let l := W.coeff 1
    let f := L.coeff 6
    let g := L.coeff 5
    let i := L.coeff 4
    let j := L.coeff 3
    let x := L.coeff 2
    let n := L.coeff 1
    let p := P.coeff 11
    M.coeff 6=x-k*i+(a*k-V.coeff 4)*f-l*g ∧
    M.coeff 5=n+(a-k)*(j+p)-l*i-g*V.coeff 4+f*(k*b-V.coeff 3) ∧
    M.coeff 3=(a-k)*n+(b-l)*x-f*V.coeff 1-g*V.coeff 2-(i-k*f)*V.coeff 3 := by
  dsimp only
  unfold firstRest
  refine ⟨?_,?_,?_⟩
  · rw [coeff_sub,coeff_action (i:=6) V W (L+freeQuot V P) (by decide),coeff_first (i:=6) V W L (by decide)]
    norm_num [-map_sub,freeQuot,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
    ring
  · rw [coeff_sub,coeff_action (i:=5) V W (L+freeQuot V P) (by decide),coeff_first (i:=5) V W L (by decide)]
    norm_num [-map_sub,freeQuot,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
    ring
  rw [coeff_sub,coeff_action_three,coeff_first (i:=3) V W L (by decide)]
  norm_num [-map_sub,freeQuot,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
  ring

#print axioms first_slots

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

theorem first_values (f : view A ω L 6=0) (p : view A ω P 11=0)
    (hk : firstK (view A ω V) (view A ω W)=0)
    (dh : directionH (view A ω V) (view A ω W)=0)
    (dj : directionJ (view A ω W) (view A ω L)=0)
    (db : view A ω V 5= -2) (dl : view A ω W 1=3)
    (d : view A ω V 2-view A ω V 4*view A ω W 2+view A ω W 2^3=0) :
    let M := firstRest V W L P
    let a := view A ω L 2-view A ω L 4*view A ω W 2
    reads A (M.coeff 6) a ∧ reads A (mixedRow W M/ω) (-8*a) := by
  intro M a
  obtain ⟨e6,e5,e3⟩ := first_slots V W L P
  have b := reads.odd (i:=5) h.ne h.good.v0 (by decide)
  have u := reads.odd (i:=3) h.ne h.good.v0 (by decide)
  have v := reads.odd (i:=1) h.ne h.good.v0 (by decide)
  have big := reads.even (i:=6) h.good.v0 (by decide)
  have y := reads.even (i:=4) h.good.v0 (by decide)
  have m := reads.even (i:=2) h.good.v0 (by decide)
  have k := reads.even (i:=2) h.good.w (by decide)
  have l := reads.odd (i:=1) h.ne h.good.w (by decide)
  have ff := reads.even (i:=6) h.good.l (by decide)
  have g := reads.odd (i:=5) h.ne h.good.l (by decide)
  have i := reads.even (i:=4) h.good.l (by decide)
  have j := reads.odd (i:=3) h.ne h.good.l (by decide)
  have x := reads.even (i:=2) h.good.l (by decide)
  have n := reads.odd (i:=1) h.ne h.good.l (by decide)
  have o := reads.odd (i:=11) h.ne h.good.p (by decide)
  have l0 := reads.of_lt (((h.good.w 1).2 (by decide)).trans_lt h.small)
  have g0 := reads.of_le (h.good.l 5).1
  have s6 : reads A (M.coeff 6) a := by
    have q := ((x.sub (k.mul i)).add (((big.mul k).sub y).mul ff)).sub (l0.mul g0)
    rw [f,mul_zero,zero_mul,add_zero,sub_zero] at q
    unfold M a
    rw [e6,mul_comm (view A ω L 4)]
    exact q
  have s5 := (((n.add ((big.sub k).mul (j.add o))).sub (l.mul i)).sub
    (g.mul y)).add (ff.mul ((k.mul b).sub u))
  have s3 := (((((big.sub k).mul n).add ((b.sub l).mul x)).sub (ff.mul v)).sub
    (g.mul m)).sub ((i.sub (k.mul ff)).mul u)
  have val := (s3.sub (k.mul s5)).sub (l.mul s6)
  have k6 : view A ω V 6=2*view A ω W 2 := sub_eq_zero.mp hk
  have u3 : view A ω V 3= -2*view A ω W 2 := by
    unfold directionH at dh
    rw [k6,db,dl] at dh
    linear_combination dh
  have j3 : view A ω L 3=view A ω W 2*view A ω L 5 := by
    unfold directionJ at dj
    rw [f] at dj
    linear_combination dj
  have v2 : view A ω V 2=view A ω V 4*view A ω W 2-view A ω W 2^3 := by
    linear_combination d
  refine ⟨s6,?_⟩
  convert val using 1
  · unfold mixedRow M
    rw [e3,e5]
    ring
  unfold a
  rw [k6,u3,j3,v2,db,dl,f,p]
  ring

#print axioms first_values
end

end Linear
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
