import FirstPeakThinPsiActual
import FirstPeakThinWindow

/-! The high target terms are negligible at one order. Independence is needed only to keep the true fifth weight label nonzero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source Tenth.Rescaled
namespace Thin
set_option maxHeartbeats 12000000
set_option maxRecDepth 62000
open Dilation
namespace UnitPhase
open FiniteLayer Support
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {ρ o M k l : K}

def obstruction (Y : K[X]) := 8*Y.coeff 27-7*Y.coeff 29*Y.coeff 30

omit [CharZero K] in
theorem physical_size (hc : CenteredAtZero A.valuation)
    (target : ∀ i : Fin 31, Y.coeff i.val=ρ^(32-i.val)*GeometricMass.target K dst₁ i) :
    let v := A.valuation
    v (obstruction Y)=v (Y.coeff 29)*v ρ^2 ∧ v (Y.coeff 29)≤v ρ^3 ∧
    ∀ i : Fin 31, v (Y.coeff i.val)=
      if i.val%2=0 then v ρ^(32-i.val) else v (Y.coeff 29)*v ρ^(29-i.val) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  have t : Y.coeff 29=ρ^3*(constants K 29*parameter K) := by
    rw [show Y.coeff 29=_ from target 29,GeometricMass.target,StagesB.scale,dst₁,
      show (29:Fin 31).val%2=1 by decide,pow_one]
    rfl
  have eq (i : Fin 31) : Y.coeff i.val=
      (if i.val%2=0 then ρ^(32-i.val) else Y.coeff 29*ρ^(29-i.val))*FiniteLayer.label K i := by
    rw [target,GeometricMass.target,StagesB.scale,dst₁,FiniteLayer.label]
    rcases Nat.mod_two_eq_zero_or_one i.val with a|a
    · simp only [a,ite_true,pow_zero,mul_one]
    have nz : constants K 29≠0 :=
      v.ne_zero_iff.mp ((unit_coeff hc _).trans_ne one_ne_zero)
    rw [t,a,pow_one,ite_eq_right one_ne_zero,ite_eq_right one_ne_zero,
      show 32-i.val=3+(29-i.val) by omega,pow_add]
    field_simp
  have e : Y.coeff 27=Y.coeff 29*ρ^2*FiniteLayer.label K 27 := by
    have f := eq 27
    rw [ite_eq_right (by decide : (27:Fin 31).val%2≠0)] at f
    exact f
  have f : Y.coeff 30=ρ^2*FiniteLayer.label K 30 := by
    have a := eq 30
    rw [ite_eq_left (by decide : (30:Fin 31).val%2=0)] at a
    exact a
  have p : reads A (8*FiniteLayer.label K 27) (8*red A (FiniteLayer.label K 27)) := by
    convert (reads.of_le (label_bound hc 27).le).twice.twice.twice using 1 <;> ring
  have q : reads A (7*FiniteLayer.label K 30) (7*red A (FiniteLayer.label K 30)) := by
    have a := reads.of_le (label_bound hc 30).le
    convert a.twice.twice.twice.sub a using 1 <;> ring
  have u := unit_read (p.sub q) (label_form hc)
  refine ⟨?_,?_,?_⟩
  · rw [show obstruction Y=Y.coeff 29*ρ^2*(8*FiniteLayer.label K 27-7*FiniteLayer.label K 30) by
      rw [obstruction,e,f];ring,map_mul,u,mul_one,map_mul,map_pow]
  · rw [t,map_mul,map_pow,map_mul,unit_coeff hc,one_mul]
    exact mul_le_of_le_one_right zero_le hc.small.le
  intro i
  rw [eq i,map_mul,label_bound hc,mul_one]
  split <;> simp only [map_mul,map_pow]

theorem psi_small (hc : CenteredAtZero A.valuation)
    (target : ∀ i : Fin 31, Y.coeff i.val=ρ^(32-i.val)*GeometricMass.target K dst₁ i)
    (hr : A.valuation ρ<1) (ho : A.valuation o≤1) (hm : A.valuation M<1)
    (hn : M≠0) (on' : o≠0)
    (hk : A.valuation k≤A.valuation M) (hl : A.valuation l≤A.valuation o*A.valuation M)
    (hy : A.valuation (Y.coeff 29)≤A.valuation o)
    (hb : A.valuation (obstruction Y)<A.valuation o*A.valuation M) :
    A.valuation (High.psiTerm Y k l)<A.valuation o*A.valuation M := by
  let v := A.valuation
  let b := v o*v M
  have pos : 0<b := mul_pos (v.pos_iff.mpr on') (v.pos_iff.mpr hn)
  obtain ⟨a,r,y⟩ := physical_size hc target
  rw [a] at hb
  have sm : v k<1 := hk.trans_lt hm
  have sl : v l<1 := hl.trans_lt ((mul_le_of_le_one_left zero_le ho).trans_lt hm)
  have lt {x t : K} (h : v x≤1) (u : v t<b) : v (x*t)<b := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le h).trans_lt u
  have rt {x t : K} (h : v x<b) (u : v t≤1) : v (x*t)<b := by rw [mul_comm];exact lt u h
  have ss {x t : K} (h : v x<1) (u : v t≤b) : v (x*t)<b := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left u zero_le).trans_lt
      ((mul_lt_mul_of_pos_right h pos).trans_eq (one_mul _))
  have rs {x t : K} (h : v x≤b) (u : v t<1) : v (x*t)<b := by rw [mul_comm];exact ss u h
  have even (i : Fin 31) (ei : i.val%2=0) : v (Y.coeff i.val)≤v ρ^2 := by
    rw [y i,ite_eq_left ei]
    exact pow_le_pow_of_le_one zero_le hr.le (by omega)
  have odd (i : Fin 31) (ei : i.val%2=1) (hi : i.val≤27) : v (Y.coeff i.val)<b := by
    rw [y i,ite_eq_right (by omega)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one zero_le hr.le (show 2≤29-i.val by omega)) zero_le) hb
  have y29 : v (Y.coeff 29)≤v ρ^2 :=
    r.trans (pow_le_pow_of_le_one zero_le hr.le (by decide))
  have y30 : v (Y.coeff 30)<1 := (even 30 (by decide)).trans_lt
    (pow_lt_one₀ zero_le hr (by decide))
  have y28 : v (Y.coeff 28)<1 := (even 28 (by decide)).trans_lt
    (pow_lt_one₀ zero_le hr (by decide))
  have pair {x : K} (h : v x≤v ρ^2) : v (x*Y.coeff 29)<b := by
    rw [mul_comm,map_mul]
    exact (mul_le_mul_of_nonneg_left h zero_le).trans_lt hb
  have ky : v (k*Y.coeff 29)≤b := by
    rw [mul_comm,map_mul]
    exact mul_le_mul hy hk zero_le zero_le
  have base (t : ℚ) : v (algebraMap ℚ K t)≤1 := (Model.rat_grade (u:=1) hc t).1
  have kl := ss sm hl
  have kky := ss sm ky
  have y27 := odd 27 (by decide) (by decide)
  have y25 := odd 25 (by decide) (by decide)
  have y23 := odd 23 (by decide) (by decide)
  have y26y := pair (even 26 (by decide))
  have y28y := pair (even 28 (by decide))
  have yy := pair y29
  rw [High.psiTerm]
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  refine v.map_add_lt ?_ ?_
  all_goals try simp only [mul_assoc]
  · exact lt (base _) (lt sm.le (lt sm.le kl))
  · exact lt (base _) (lt sl.le (ss sl hl))
  · exact lt (base _) y23
  · exact lt (base _) (lt sm.le y25)
  · exact lt (base _) (rs hl ((even 26 (by decide)).trans_lt
      (pow_lt_one₀ zero_le hr (by decide))))
  · exact lt (base _) (lt sm.le (lt sm.le y27))
  · exact lt (base _) (lt sm.le (rs hl y28))
  · exact lt (base _) (lt sm.le kky)
  · exact lt (base _) y26y
  · exact lt (base _) (lt sm.le y28y)
  · exact lt (base _) (lt sl.le yy)
  · exact lt (base _) (lt (hy.trans ho) yy)
  · exact lt (base _) (lt sm.le (lt sm.le (rs hl y30)))
  · exact lt (base _) (rt y25 y30.le)
  · exact lt (base _) (lt sm.le (rt y27 y30.le))
  · exact lt (base _) (rs hl (Six.small_times _ y28 y30.le))
  · exact lt (base _) (by rw [←mul_assoc,←mul_assoc];exact rt (by rw [mul_assoc];exact kky) y30.le)
  · exact lt (base _) (by rw [←mul_assoc];exact rt y28y y30.le)
  · exact lt (base _) (lt sm.le (rs hl (Six.small_times _ y30 y30.le)))
  · exact lt (base _) (rt y27 (Six.times_bounded _ y30.le y30.le))
  · exact lt (base _) (by rw [←mul_assoc];exact rs ky (Six.small_times _ y30 y30.le))
  · exact lt (base _) (rs hl (Six.small_times _ y30 (Six.times_bounded _ y30.le y30.le)))
  exact lt (base _) (by
    rw [←mul_assoc,mul_comm (Y.coeff 29)]
    exact rt (pair (even 30 (by decide))) (Six.times_bounded _ y30.le y30.le))

#print axioms physical_size
#print axioms psi_small
end UnitPhase
end Thin
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
