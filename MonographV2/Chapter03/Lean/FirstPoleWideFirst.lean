import FirstPoleWideLocal
import FirstPoleWideEntry
import FirstPoleWideRowThree
import FirstPoleSystem

/-! The ratio of the constant shift to the square of the quartic cannot have valuation one when the odd direction has the target scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

theorem not_flat (hc : CenteredAtZero A.valuation) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded A.valuation (highCoeffs x.val))
    {ω : K} (hn : ω≠0) (scale : A.valuation ω=oddScale A.valuation x)
    (small : A.valuation (parameter K)<A.valuation ω) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    view A ω W 1=0 → view A ω L 5=0 → view A ω L 3=view A ω P 11 → False := by
  intro w Y T W L P ew eg ej
  let v := A.valuation
  let V := vOf Y T
  let u := oddScale A.valuation x
  rw [scale] at small
  have hu := oddScale_pos v x
  have three : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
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
  obtain ⟨_,t0,v0,p0,w0,l0,_⟩ := scaled_divisions hc x ht
  have dh : v (W.coeff 1)<v ω ∧ v (L.coeff 5)<v ω ∧ v (L.coeff 3-P.coeff 11)<v ω := by
    rw [←scale] at p0 w0 l0
    have lh := reads.odd (i:=1) hn w0 (by decide)
    have gh := reads.odd (i:=5) hn l0 (by decide)
    have jh := (reads.odd (i:=3) hn l0 (by decide)).sub (reads.odd (i:=11) hn p0 (by decide))
    change reads A (W.coeff 1/ω) (view A ω W 1) at lh
    change reads A (L.coeff 5/ω) (view A ω L 5) at gh
    change reads A (L.coeff 3/ω-P.coeff 11/ω) (view A ω L 3-view A ω P 11) at jh
    rw [ew] at lh
    rw [eg] at gh
    rw [ej,sub_self,←sub_div] at jh
    exact ⟨strict_odd hn lh,strict_odd hn gh,strict_odd hn jh⟩
  change A.valuation (W.coeff 1)<A.valuation ω ∧ A.valuation (L.coeff 5)<A.valuation ω ∧
    A.valuation (L.coeff 3-P.coeff 11)<A.valuation ω at dh
  rw [scale] at dh
  obtain ⟨hw,bg',bj⟩ := dh
  have hy' (j : ℕ) (hj : j%2=1) : v (Y.coeff j)<u :=
    ((target_grade v (v (parameter K)) hc x le_rfl j).2 hj).trans_lt small
  have bg : v w.g<u := by rw [←ok.L5];exact bg'
  obtain ⟨a,b⟩ := reverse_nine hu three T V W L P (Y%ₘT) Y hT hY ok.cent hV hW
    hL hP hO t0 v0 w0 p0 hy' hw bg' bj
  rw [ok.b] at a
  have q : oddScale v x < u := max_lt (max_lt small a) (max_lt bg b)
  exact (lt_irrefl u) q

#print axioms not_flat
end

section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}


theorem target_unit_impossible (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (pole : 1<A.valuation (origInput x.val).t)
    (scale : oddScale A.valuation x = A.valuation (parameter K)) :
    let w := origInput x.val
    A.valuation ((w.t⁻¹)^2*w.c)≠1 := by
  let : CharZero (ResidueField A) := residual_charZero hc
  intro w unit
  have win := actual_window hc x ht pole (parameter_ne K) scale.symm hc.small
  have pivot := original_pivot hc x scale.symm win unit.ge
  have label := (upper_labels hc x ht (parameter_ne K) scale.symm).1 rfl
  have nz : red A ((w.t⁻¹)^2*w.c)≠0 :=
    fun z => (not_lt_of_ge unit.ge) ((red_vanish unit.le).mp z)
  obtain ⟨a,b,j⟩ := win.unit_three unit
  exact no_two_extra hc x ht scale (pivot.realized nz a b j (win.unit_row unit) label)

#print axioms target_unit_impossible
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
