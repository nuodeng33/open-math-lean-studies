import FirstPoleError
import FirstPoleScales

/-! Low-pole bounds at every actual point. The constant coefficient
and the two free parameters may have poles. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {K Γ : Type} [Field K] [CharZero K] [Algebra PencilField K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

theorem projected_size (hc : CenteredAtZero v) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded v (highCoeffs x.val)) (h4 : v ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size v (origInput x.val).s (origInput x.val).r)
    (i : ℕ) (hi : 4 < i ∨ i=3) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let e := (pOf Y T).coeff 11
    (parityGrade v (oddScale v x)).pure i
      (w.s*((lOf Y T).coeff i-(if i=3 then e else 0))) := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let e := P.coeff 11
  let u := oddScale v x
  let g := parityGrade v u
  let h := W.coeff 2 / 2
  let d := w.c-h*w.s
  have hk : 2*h=W.coeff 2 := by unfold h;ring
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have hT : T=L+V*W := (modByMonic_add_div _ _).symm
  have hV : Centered V 8 := v_top hy ok.cent
  have hW : Centered W 4 := w_top hy ok.cent
  have hL : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound hy ok.cent))
      ok.L7 (by decide)
  obtain ⟨hu,t0,v0,p0,w0,l0,o0⟩ := scaled_divisions hc x ht
  obtain ⟨hs,_,_,hd,_⟩ := displacements hc x ht h4 pole
  obtain ⟨hr,hw⟩ := scaled_displacements hc x ht h4 pole
  have half {z : K} (hz : v (2*z)≤1) : v z≤1 := by
    rwa [map_mul,two,one_mul] at hz
  have hh : v h≤1 := half (by rw [hk]; exact (w0 2).1)
  have hd' : v d≤1 := by
    apply half
    rw [show 2*d=2*w.c-W.coeff 2*w.s by unfold d;rw [←hk];ring]
    exact hd
  obtain ⟨a,b⟩ := bounded_parts v u T V W L P (Y%ₘT) w.t d w.r h
    t0 v0 w0 l0 p0 o0 hu h4 hd' hr hh
  have eq : cut V i (Y%ₘAffineB.twelfth x.val)=0 := cut_original x.val i hi
  change cut V i (AffineB.F x.val%ₘAffineB.twelfth x.val)=0 at eq
  rw [actual_split x.val h,cut_sub,cut_add,cut_add,cut_scale,cut_scale,cut_scale,
    cut_axis _ _ hi,mul_zero,sub_zero] at eq
  have hcol := bound_column v u w.s _ _ _ i (bounded_cut v u V _ i v0 a)
    (bounded_cut v u V _ i v0 b) hs eq.symm
  change g.pure i (w.s*cut V i (squarePart T V W P w.t d w.r h)) at hcol
  rw [cut_square _ _ _ _ _ _ _ _ _ hT hV hW hL hk i hi] at hcol
  have hmul : g.pure i (w.s*W.coeff 1*V.coeff (i-1)) := by
    have hv' : v (V.coeff (i-1)) ≤ 1 := (v0 _).1
    have hprod : v (w.s*W.coeff 1*V.coeff (i-1)) ≤ u := by
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le hv').trans hw
    exact ⟨hprod.trans hu,fun _ => hprod⟩
  have out := g.neg (g.add hcol hmul)
  change g.pure i (w.s*(L.coeff i-(if i=3 then P.coeff 11 else 0)))
  convert out using 1
  ring

theorem projected_columns (hc : CenteredAtZero v) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded v (highCoeffs x.val)) (h4 : v ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size v (origInput x.val).s (origInput x.val).r) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let e := (pOf Y T).coeff 11
    let u := oddScale v x
    v (w.s*(wOf Y T).coeff 1) ≤ u ∧ v (w.s*w.f) ≤ 1 ∧
      v (w.s*w.g) ≤ u ∧ v (w.s*((lOf Y T).coeff 3-e)) ≤ u := by
  have ok := sectionT_ok (AffineB.F_top x.val) (origInput x.val)
  have a := (projected_size hc x ht h4 pole 6 (by decide)).1
  have b := (projected_size hc x ht h4 pole 5 (by decide)).2 (by decide)
  have c := (projected_size hc x ht h4 pole 3 (by decide)).2 (by decide)
  rw [ite_eq_right (by decide : (6:ℕ)≠3),sub_zero,ok.L6] at a
  rw [ite_eq_right (by decide : (5:ℕ)≠3),sub_zero,ok.L5] at b
  rw [ite_eq_left rfl] at c
  exact ⟨(scaled_displacements hc x ht h4 pole).2,a,b,c⟩

#print axioms projected_size
#print axioms projected_columns
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
