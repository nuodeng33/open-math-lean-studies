import FirstPoleOrder

/-! Triangular recovery for the exact original fiber. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2050000
set_option maxRecDepth 23500

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]
    {D : IntermediateField ℚ (ResidueField A)}

theorem cut_elimination (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size A.valuation (origInput x.val).s (origInput x.val).r)
    (a : ∀ j, j≤6 → view A (parameter K) (secV (AffineB.F x.val) (origInput x.val)) j∈D)
    (b : ∀ j, j=0 ∨ j=2 → view A (parameter K) (secW (AffineB.F x.val) (origInput x.val)) j∈D)
    (c : ∀ j, j=1 ∨ j=2 → view A (parameter K)
      (lOf (AffineB.F x.val) (sectionT (AffineB.F x.val) (origInput x.val))) j∈D)
    (t : red A (origInput x.val).t∈D)
    (p : ∀ j, j=6 ∨ j=7 ∨ j=8 ∨ j=11 → view A (parameter K)
      (pOf (AffineB.F x.val) (sectionT (AffineB.F x.val) (origInput x.val))) j∈D) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let P := pOf Y T
    let τ := parameter K
    let z := scaledSlot A τ w.s (lOf Y T) P
    slopeTrace A τ Y w ∈ D ∧ view A τ P 5 ∈ D ∧
    (z 6 ∈ D ↔ view A τ P 4 ∈ D) ∧
    (z 5 ∈ D ↔ view A τ P 3 ∈ D) ∧
    (view A τ P 3 ∈ D → (z 3 ∈ D ↔ view A τ P 1 ∈ D)) := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let τ := parameter K
  have hn : τ≠0 := parameter_ne K
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have hT : T=L+V*W := (modByMonic_add_div _ _).symm
  have hV : Centered V 8 := v_top hy ok.cent
  have hW : Centered W 4 := w_top hy ok.cent
  have hL : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound hy ok.cent))
      ok.L7 (by decide)
  have sc := scaled_divisions hc x ht
  have col := projected_columns hc x ht h4 pole
  rw [oddScale_eq hc x ht h4 pole] at sc col
  obtain ⟨_,_,v0,p0,w0,l0,_⟩ := sc
  obtain ⟨hl,hf,hg,hj⟩ := col
  have hu := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr hn)
  have hs := (displacements hc x ht h4 pole).1
  have tv : tracked A τ D V := tracked_centered (n:=6) hV (by decide) v0 a
  have tw : tracked A τ D W := by
    refine tracked_centered (n:=2) hW (by decide) w0 ?_
    intro i hi
    by_cases hi' : i=1
    · subst i
      rw [view,view_vanish hn (tiny_factor hu hs hl) (by decide)]
      exact D.zero_mem
    exact b i (by omega)
  let h := W.coeff 2/2
  let d := w.c-h*w.s
  have pe : known A τ D 11 (P.coeff 11) := ⟨p0 _,p 11 (by decide)⟩
  have p8 : known A τ D 8 (P.coeff 8) := ⟨p0 _,p 8 (by decide)⟩
  have p9 : known A τ D 9 (P.coeff 9) := by
    have e9 : P.coeff 9 = V.coeff 6 * P.coeff 11 := by
      change (pOf Y T).coeff 9 = (vOf Y T).coeff 6 * (pOf Y T).coeff 11
      rw [ok.P9,ok.P11,mul_assoc]
    rw [e9]
    exact ((tv.known_at 6).mul hn hc.small pe).cast (by decide)
  have tl : tracked A τ D L :=
    tracked_lower hn hc.small hT ok.z0 ok.z4 hL l0 tv tw pe c (tiny_factor hu hs hj)
      (by rw [show L.coeff 5=w.g from ok.L5];exact tiny_factor hu hs hg)
      (by rw [show L.coeff 6=w.f from ok.L6];exact tiny_factor zero_lt_one hs hf)
  have tt : tracked A τ D T := by
    rw [hT]
    exact tl.add hn (tv.mul hn hc.small tw)
  have kt : known A τ D 0 w.t := ⟨⟨h4,fun h => False.elim (by omega)⟩,
      by rw [layer_even _ _ (by decide)];exact t⟩
  obtain ⟨kh,kd,kr⟩ := first_offsets hc x ht h4 pole tw p8.2 pe.2
  have base : tracked A τ D (basePart T V W L P w.t d w.r h) :=
    tracked_base hn hc.small tt tv tw tl pe p8 kt kd kr kh
  exact triangular_rows (s:=w.s) hn hc.small (slopeTrace A τ Y w)
    hV hL tv base kh p0 (p 6 (by decide)) (p 7 (by decide)) p8.2 p9.2
    (fun i hi => retained_row hc x ht h4 pole i hi)

#print axioms cut_elimination
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
