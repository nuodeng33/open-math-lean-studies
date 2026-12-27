import FirstPoleWideCore
import FirstPoleEvenLabels

/-! Fifteen generators for the even labels suffice when the top octic coefficient is fixed or when collinearity fixes the sixth entry. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
open MultiplicationBudget.BReflection.QuarterRank Tangent
variable {E : Type} [Field E] [CharZero E]
namespace EarlySection
variable (z : EarlySection E)

def last_scalar : Prop :=
  ∃ a : E, ∀ D : IntermediateField ℚ E, z.W.coeff 1∈D → a∈D →
    z.V.coeff 3∈D ∧ (written D z.T → written D z.V → written D z.W →
      written D z.L → z.P.coeff 4∈D → z.P.coeff 3∈D)

theorem first_scalar (h : z.V.coeff 3=2*z.W.coeff 1) : z.last_scalar := by
  refine ⟨z.P.coeff 3,?_⟩
  intro D k p
  rw [h,two_mul]
  exact ⟨D.add_mem k k,fun _ _ _ _ _ => p⟩

theorem represented (b : z.d.coeff 2≠0) (f : z.L.coeff 3=0)
    (j : z.h.coeff 1=z.W.coeff 1*z.h.coeff 2) (last : z.last_scalar) :
    ∃ u : Fin 15 → E, written (IntermediateField.adjoin ℚ (Set.range u))
      (z.R+z.T*z.P+z.T*z.T*z.V) := by
  obtain ⟨a,select⟩ := last
  let u : Fin 15 → E := ![z.V.coeff 0,z.V.coeff 2,z.W.coeff 0,z.W.coeff 1,
    z.P.coeff 0,z.P.coeff 1,z.P.coeff 2,z.P.coeff 4,
    z.R.coeff 0,z.R.coeff 1,z.R.coeff 2,z.R.coeff 3,z.R.coeff 4,z.R.coeff 5,a]
  let D := IntermediateField.adjoin ℚ (Set.range u)
  have all (i : Fin 15) : u i∈D := IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩
  have C0 : z.V.coeff 0∈D := all 0
  have C2 : z.V.coeff 2∈D := all 1
  have wm : z.W.coeff 0∈D := all 2
  have wk : z.W.coeff 1∈D := all 3
  obtain ⟨av,aux⟩ := select D wk (all 14)
  have two : (2:E)∈D := by rw [show (2:E)=1+1 by ring];exact D.add_mem D.one_mem D.one_mem
  have vd : z.V.coeff 1∈D := by
    have q := z.axis_intercept b f j
    unfold Front.G₀ Front.intercept at q
    rw [show z.V.coeff 1=z.V.coeff 3*z.W.coeff 0-z.V.coeff 3*z.W.coeff 1^2+
      z.V.coeff 2*z.W.coeff 1-2*z.W.coeff 0*z.W.coeff 1+z.W.coeff 1^3 by
        linear_combination -q]
    rw [show z.W.coeff 1^2=z.W.coeff 1*z.W.coeff 1 by ring,
      show z.W.coeff 1^3=z.W.coeff 1*z.W.coeff 1*z.W.coeff 1 by ring]
    exact D.add_mem (D.sub_mem (D.add_mem (D.sub_mem (D.mul_mem av wm)
      (D.mul_mem av (D.mul_mem wk wk))) (D.mul_mem C2 wk))
      (D.mul_mem (D.mul_mem two wm) wk)) (D.mul_mem (D.mul_mem wk wk) wk)
  have v : written D z.V := by
    apply written.leading z.mv z.dv
    intro i hi
    interval_cases i
    · exact C0
    · exact vd
    · exact C2
    · exact av
  have w : written D z.W := by
    apply written.leading z.mw z.dw
    intro i hi
    interval_cases i
    · exact wm
    · exact wk
  have back (i : ℕ) (r : z.T.coeff i=0) : z.L.coeff i∈D := by
    rw [z.tot,coeff_add] at r
    rw [eq_neg_of_add_eq_zero_left r]
    exact D.neg_mem (v.mul w i)
  have l : written D z.L := by
    apply written.capped z.dl
    intro i hi
    interval_cases i
    · exact back _ z.nt0
    · rw [z.low_even b f];exact D.mul_mem (back _ z.nt2) wk
    · exact back _ z.nt2
    rw [f];exact D.zero_mem
  have t : written D z.T := by rw [z.tot];exact l.add (v.mul w)
  have p : written D z.P := by
    apply written.capped z.smallP
    intro i hi
    interval_cases i
    · exact all 4
    · exact all 5
    · exact all 6
    · exact aux t v w l (all 7)
    · exact all 7
  have r : written D z.R := by
    apply written.capped z.dr
    intro i hi
    interval_cases i
    · exact all 8
    · exact all 9
    · exact all 10
    · exact all 11
    · exact all 12
    · exact all 13
  exact ⟨u,(r.add (t.mul p)).add ((t.mul t).mul v)⟩

#print axioms represented
end EarlySection
end

section
open MultiplicationBudget.BReflection.QuarterRank Tangent
variable {E : Type} [Field E] [CharZero E]
namespace EarlySection
variable (z : EarlySection E)

def Along (D : IntermediateField ℚ E) (b x : E) : Prop := ∃ d∈D, x=b*d
namespace Along
variable {D : IntermediateField ℚ E} {b x y : E}

theorem base : Along D b b := ⟨1,D.one_mem,(mul_one _).symm⟩
theorem zero : Along D b 0 := ⟨0,D.zero_mem,(mul_zero _).symm⟩
theorem add (h : Along D b x) (k : Along D b y) : Along D b (x+y) := by
  obtain ⟨a,c,h⟩ := h
  obtain ⟨d,e,k⟩ := k
  exact ⟨a+d,D.add_mem c e,by rw [h,k,mul_add]⟩
theorem sub (h : Along D b x) (k : Along D b y) : Along D b (x-y) := by
  obtain ⟨a,c,h⟩ := h
  obtain ⟨d,e,k⟩ := k
  exact ⟨a-d,D.sub_mem c e,by rw [h,k,mul_sub]⟩
theorem right (h : Along D b x) (k : y∈D) : Along D b (x*y) := by
  obtain ⟨a,c,h⟩ := h
  exact ⟨a*y,D.mul_mem c k,by rw [h,mul_assoc]⟩
theorem left (h : Along D b x) (k : y∈D) : Along D b (y*x) := by
  rw [mul_comm]
  exact h.right k
theorem quot (h : Along D b x) (k : y∈D) : Along D b (x/y) := by
  rw [div_eq_mul_inv]
  exact h.right (D.inv_mem k)
end Along

theorem odd_projection (g : z.h.coeff 2=0) (j : z.h.coeff 1=0)
    {D : IntermediateField ℚ E} (t : written D z.T) (v : written D z.V)
    (w : written D z.W) (l : written D z.L) (p4 : z.P.coeff 4∈D) :
    Along D (z.d.coeff 2) (z.J.coeff 2) := by
  have two : (2:E)∈D := by rw [show (2:E)=1+1 by ring];exact D.add_mem D.one_mem D.one_mem
  have three : (3:E)∈D := by rw [show (3:E)=2+1 by ring];exact D.add_mem two D.one_mem
  have wm : z.W.coeff 0^2∈D := by rw [pow_two];exact D.mul_mem (w 0) (w 0)
  have wk : z.W.coeff 1^2∈D := by rw [pow_two];exact D.mul_mem (w 1) (w 1)
  let b := z.d.coeff 2
  have y : Along D b (z.d.coeff 2) := Along.base
  have k0 : Along D b (z.k.coeff 0) := by
    rw [z.toFront.first_odd]
    exact (y.left (D.neg_mem three)).quot two
  have d1 : Along D b (z.d.coeff 1) := by
    rw [z.toFront.second_odd]
    exact y.left (D.sub_mem (v 3) (w 1))
  have d0 : Along D b (z.d.coeff 0) := by
    rw [z.toFront.third_odd,g,mul_zero,zero_div,sub_zero]
    exact y.right (D.add_mem (D.sub_mem (D.add_mem (D.mul_mem (D.neg_mem (v 3)) (w 1))
      (v 2)) (w 0)) wk)
  have h0 : Along D b (z.h.coeff 0) := by
    rw [z.m_slot,g,zero_mul,add_zero]
    have nb : Along D b (-z.d.coeff 2) := by
      rw [←neg_one_mul]
      exact y.left (D.neg_mem D.one_mem)
    apply (nb.quot two).right
    have fst := D.mul_mem (D.mul_mem (D.mul_mem (D.neg_mem three) (v 3)) (w 0)) (w 1)
    have snd := D.mul_mem (D.mul_mem three (v 2)) (w 0)
    exact D.add_mem (D.sub_mem (D.add_mem (D.sub_mem (D.sub_mem
      (D.add_mem fst snd) (D.mul_mem three (v 0))) (D.mul_mem (l 3) (w 1)))
      (l 2)) (D.mul_mem three wm)) (D.mul_mem (D.mul_mem three (w 0)) wk)
  have a0 : Along D b (z.H.coeff 0) := by
    rw [z.direction0]
    exact (h0.add (d0.right (w 0))).add (k0.left (v 0))
  have a1 : Along D b (z.H.coeff 1) := by
    rw [z.toFront.odd1,j,zero_add]
    exact ((d0.right (w 1)).add (d1.right (w 0))).add (k0.left (v 1))
  have a2 : Along D b (z.H.coeff 2) := by
    rw [z.toFront.odd2,g,zero_add]
    exact ((d0.add (d1.right (w 1))).add (y.right (w 0))).add (k0.left (v 2))
  have a4 : Along D b (z.H.coeff 4) := by
    rw [z.toFront.odd4]
    exact y.add k0
  have m2 : Along D b (z.M.coeff 2) := by
    rw [show z.M.coeff 2=0-z.H.coeff 4*z.P.coeff 4 by linear_combination -z.balance8]
    exact Along.zero.sub (a4.right p4)
  have pre := ((d1.left (t 1)).add (d0.left (t 2))).add
    ((((a0.right (v 2)).add (a1.right (v 1))).add (a2.right (v 0))).left two)
  have eq := z.jet2
  rw [show z.J.coeff 2=z.M.coeff 2-
      (z.T.coeff 1*z.d.coeff 1+z.T.coeff 2*z.d.coeff 0+
        2*(z.H.coeff 0*z.V.coeff 2+z.H.coeff 1*z.V.coeff 1+z.H.coeff 2*z.V.coeff 0)) by
      linear_combination eq]
  exact m2.sub pre

#print axioms odd_projection
end EarlySection
end

section
open MultiplicationBudget.BReflection.QuarterRank Tangent
variable {E : Type} [Field E] [CharZero E]
namespace EarlySection
variable (z : EarlySection E)

theorem final_scalar (b : z.d.coeff 2≠0) (g : z.h.coeff 2=0) (j : z.h.coeff 1=0)
    {u : E}
    (e6 : z.P.coeff 3-z.P.coeff 4*z.V.coeff 3=u*(z.V.coeff 3-2*z.W.coeff 1))
    (e5 : z.J.coeff 2-z.P.coeff 4*z.d.coeff 2=u*(z.d.coeff 2-2*z.k.coeff 0)) :
    z.last_scalar := by
  refine ⟨z.V.coeff 3,?_⟩
  intro D k a
  refine ⟨a,?_⟩
  intro t v w l p
  obtain ⟨s,hs,y⟩ := z.odd_projection g j t v w l p
  rw [y,z.toFront.first_odd] at e5
  have ratio : u=(s-z.P.coeff 4)/4 := by
    apply mul_right_cancel₀ b
    linear_combination -e5/4
  have two : (2:E)∈D := by rw [show (2:E)=1+1 by ring];exact D.add_mem D.one_mem D.one_mem
  have four : (4:E)∈D := by rw [show (4:E)=2+2 by ring];exact D.add_mem two two
  have u0 : u∈D := by rw [ratio];exact D.div_mem (D.sub_mem hs p) four
  rw [show z.P.coeff 3=u*(z.V.coeff 3-2*z.W.coeff 1)+z.P.coeff 4*z.V.coeff 3 by
    linear_combination e6]
  exact D.add_mem (D.mul_mem u0 (D.sub_mem a (D.mul_mem two k))) (D.mul_mem p a)

#print axioms final_scalar
end EarlySection
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
