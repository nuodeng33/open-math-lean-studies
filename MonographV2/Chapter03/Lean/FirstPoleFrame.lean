import FirstPoleRead
import FirstPoleUnitScale

/-! These coefficients suffice to reconstruct the original labels in
the residue field. Three missing L coefficients are read from the
low equations, and the constant and quartic ones from T. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 22000

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]

def coeffField (A : ValuationSubring K) [CharZero (ResidueField A)]
    (D : IntermediateField ℚ (ResidueField A)) (x : AffineB.Fiber (target K dst₁)) :=
  let Y := AffineB.F x.val
  let T := sectionT Y (origInput x.val)
  let b := view A (parameter K)
  (∀ j, j≤6 → b (vOf Y T) j ∈ D) ∧
    (∀ j, j=0 ∨ j=2 → b (wOf Y T) j ∈ D) ∧
    (∀ j, j=1 ∨ j=2 → b (lOf Y T) j ∈ D) ∧
    (∀ j, j≤8 ∨ j=11 → b (pOf Y T) j ∈ D) ∧
    (∀ j, j≤11 → b (Y%ₘT) j ∈ D)

theorem coefficient_test (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size A.valuation (origInput x.val).s (origInput x.val).r)
    {D : IntermediateField ℚ (ResidueField A)} (rows : coeffField A D x) :
    tracked A (parameter K) D (AffineB.F x.val) := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let τ := parameter K
  have hn : τ≠0 := parameter_ne K
  have hY : Y%ₘT+T*P+T*T*V=Y := v_decompose Y T
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have hT : T=L+V*W := (modByMonic_add_div _ _).symm
  have hV : Centered V 8 := v_top hy ok.cent
  have hW : Centered W 4 := w_top hy ok.cent
  have hL : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound hy ok.cent))
      ok.L7 (by decide)
  have hP : P.natDegree≤11 := Nat.le_of_lt_succ (p_bound ok.cent)
  have hO : (Y%ₘT).natDegree ≤11 :=
    Nat.le_of_lt_succ (rem_bound ok.cent.monic ok.cent.degree (by decide))
  have sc := scaled_divisions hc x ht
  have col := projected_columns hc x ht h4 pole
  rw [oddScale_eq hc x ht h4 pole] at sc col
  obtain ⟨_,_,v0,p0,w0,l0,o0⟩ := sc
  obtain ⟨hl,hf,hg,hj⟩ := col
  have hu := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr hn)
  have hs := (displacements hc x ht h4 pole).1
  obtain ⟨a,b,c,d,e⟩ := rows
  have tv : tracked A τ D V := tracked_centered (n:=6) hV (by decide) v0 a
  have tw : tracked A τ D W := by
    refine tracked_centered (n:=2) hW (by decide) w0 ?_
    intro i hi
    by_cases hi' : i=1
    · subst i
      rw [view,view_vanish hn (tiny_factor hu hs hl) (by decide)]
      exact D.zero_mem
    exact b i (by omega)
  have h9 : P.coeff 9 = V.coeff 6 * P.coeff 11 := by
    change (pOf Y T).coeff 9 = (vOf Y T).coeff 6 * (pOf Y T).coeff 11
    rw [ok.P9,ok.P11,mul_assoc]
  have tp := tracked_p hn hc.small hP p0 tv ok.P10 h9 d
  have tl : tracked A τ D L :=
    tracked_L hn hc.small hT ok.z0 ok.z4 hL l0 tv tw tp c (tiny_factor hu hs hj)
      (by rw [show L.coeff 5=w.g from ok.L5];exact tiny_factor hu hs hg)
      (by rw [show L.coeff 6=w.f from ok.L6];exact tiny_factor zero_lt_one hs hf)
  have to' : tracked A τ D (Y%ₘT) := tracked_degree hO o0 e
  exact tracked.eval_rows hn hc.small hT hY tv tw tl tp to'

theorem three_relations_suffice (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size A.valuation (origInput x.val).s (origInput x.val).r)
    (z : Fin 30 → ResidueField A)
    (rows : coeffField A (IntermediateField.adjoin ℚ (Set.range z)) x) : False :=
  too_few hc x z (by decide) (coefficient_test hc x ht h4 pole rows)

#print axioms coefficient_test
#print axioms three_relations_suffice
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
