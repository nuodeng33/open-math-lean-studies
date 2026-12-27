import FirstPoleCollinear

/-! Both alternatives use the same two upper coefficients. An extra
parameter is needed on the locus where the leading pair is nonzero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000


variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}

theorem free_top_columns (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    {ω : K} (hn : ω≠0) (hd : oddScale A.valuation x ≤ A.valuation ω) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let v := view A ω (vOf Y T)
    let k := view A ω (wOf Y T)
    let l := view A ω (lOf Y T)
    let p := view A ω (pOf Y T)
    let R := absorbedRow x ω
    red A (R 6).e = v 6-2*k 2 ∧
    red A (R 5).e = v 5-2*k 1 ∧
    red A (R 3).e = 2*(v 6-k 2)*(v 5-k 1)-v 3 ∧
    red A (R 6).z = l 6 ∧ red A (R 5).z = l 5 ∧ red A (R 3).z = l 3-p 11 := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let L := lOf Y T
  let P := pOf Y T
  let v := view A ω V
  let k := view A ω W
  let l := view A ω L
  let p := view A ω P
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  obtain ⟨_,_,v0,p0,w0,l0,_⟩ := scaled_divisions hc x ht
  have v1 := stretch_grade hd v0
  have p1 := stretch_grade hd p0
  have w1 := stretch_grade hd w0
  have l1 := stretch_grade hd l0
  have a : reads A (V.coeff 6) (v 6) := reads.even v1 (by decide)
  have b : reads A (V.coeff 5/ω) (v 5) := reads.odd hn v1 (by decide)
  have c : reads A (V.coeff 3/ω) (v 3) := reads.odd hn v1 (by decide)
  have h : reads A (W.coeff 2) (k 2) := reads.even w1 (by decide)
  have m : reads A (W.coeff 1/ω) (k 1) := reads.odd hn w1 (by decide)
  have f : reads A (L.coeff 6) (l 6) := reads.even l1 (by decide)
  have r : reads A (L.coeff 5/ω) (l 5) := reads.odd hn l1 (by decide)
  have z : reads A (L.coeff 3/ω) (l 3) := reads.odd hn l1 (by decide)
  have e : reads A (P.coeff 11/ω) (p 11) := reads.odd hn p1 (by decide)

  let R := shiftR3 Q V U
  obtain ⟨r6,r5,r3,u2,u1,_⟩ := top_three hy ok.cent
  change U.coeff 2=V.coeff 6-W.coeff 2 at u2
  change U.coeff 1=V.coeff 5-W.coeff 1 at u1
  change R.coeff 6=V.coeff 6-2*W.coeff 2 at r6
  change R.coeff 5=V.coeff 5-2*W.coeff 1 at r5
  change R.coeff 3=2*U.coeff 1*U.coeff 2-V.coeff 3 at r3
  have e6 : reads A (R.coeff 6) (v 6-2*k 2) := r6.symm ▸ a.sub h.twice
  have e5 : reads A (R.coeff 5/ω) (v 5-2*k 1) := by
    rw [r5,sub_div,mul_div_assoc]
    exact b.sub m.twice
  have u : reads A (U.coeff 1/ω) (v 5-k 1) := by
    rw [u1,sub_div]
    exact b.sub m
  have e3 : reads A (R.coeff 3/ω) (2*(v 6-k 2)*(v 5-k 1)-v 3) := by
    rw [r3,show (2*U.coeff 1*U.coeff 2-V.coeff 3)/ω =
        2*U.coeff 2*(U.coeff 1/ω)-V.coeff 3/ω by ring, u2]
    exact ((a.sub h).twice.mul u).sub c
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change red A (R.coeff 6/ω^(6%2))=_
    rw [show (6:ℕ)%2=0 from rfl,pow_zero,div_one]
    exact e6.2
  · change red A (R.coeff 5/ω^(5%2))=_
    rw [show (5:ℕ)%2=1 from rfl,pow_one]
    exact e5.2
  · change red A (R.coeff 3/ω^(3%2))=_
    rw [show (3:ℕ)%2=1 from rfl,pow_one]
    exact e3.2
  · change red A ((L.coeff 6-0)/ω^(6%2))=_
    rw [show (6:ℕ)%2=0 from rfl,pow_zero,div_one,sub_zero]
    exact f.2
  · change red A ((L.coeff 5-0)/ω^(5%2))=_
    rw [show (5:ℕ)%2=1 from rfl,pow_one,sub_zero]
    exact r.2
  change red A ((L.coeff 3-P.coeff 11)/ω^(3%2))=_
  rw [show (3:ℕ)%2=1 from rfl,pow_one,sub_div]
  exact (z.sub e).2

theorem rank_at_pole (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hx : 1 < A.valuation (origInput x.val).x)
    {ω : K} (hn : ω≠0) (hd : oddScale A.valuation x ≤ A.valuation ω)
    (hr : A.valuation (origInput x.val).r ≤ A.valuation ω) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let v := view A ω (vOf Y T)
    let k := view A ω (wOf Y T)
    let l := view A ω (lOf Y T)
    let p := view A ω (pOf Y T)
    (v 6=2*k 2 ∧ v 5=2*k 1) ∨
    ∃ t : ResidueField A, l 6=t*(v 6-2*k 2) ∧ l 5=t*(v 5-2*k 1) ∧
      l 3-p 11=t*(2*(v 6-k 2)*(v 5-k 1)-v 3) := by
  intro w Y T v k l p
  obtain ⟨e6,e5,e3,z6,z5,z3⟩ := free_top_columns hc x ht hn hd
  have cols (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :=
    CubicRow.pole_limits (absorbed_equation x ω j hj)
      (absorbed_integral hc x ht h4 hn hd hr j hj) hx
  rcases lt_or_ge (A.valuation (w.u/w.x^3)) 1 with h|h
  · exact Or.inl ⟨sub_eq_zero.mp (e6.symm.trans ((cols 6 (by decide)).1 h)),
      sub_eq_zero.mp (e5.symm.trans ((cols 5 (by decide)).1 h))⟩
  refine Or.inr ⟨-red A ((w.u/w.x^3)⁻¹),?_,?_,?_⟩
  · exact z6.symm.trans (((cols 6 (by decide)).2 h).trans (congrArg (fun t => -red A ((w.u/w.x^3)⁻¹)*t) e6))
  · exact z5.symm.trans (((cols 5 (by decide)).2 h).trans (congrArg (fun t => -red A ((w.u/w.x^3)⁻¹)*t) e5))
  exact z3.symm.trans (((cols 3 (by decide)).2 h).trans (congrArg (fun t => -red A ((w.u/w.x^3)⁻¹)*t) e3))

/-- Three residue scalars suffice in both charts, including the
case where the two leading coefficients vanish at the same time. -/
theorem pole_three_scalars {E : Type} [Field E] [CharZero E]
    (v k l p : ℕ → E)
    (h : v 3 = v 6*k 1 + v 5*k 2 - 2*k 2*k 1)
    (j : l 3 = k 2*l 5 + k 1*l 6)
    (rank : (v 6=2*k 2 ∧ v 5=2*k 1) ∨
       ∃ t : E, l 6=t*(v 6-2*k 2) ∧ l 5=t*(v 5-2*k 1) ∧
         l 3-p 11=t*(2*(v 6-k 2)*(v 5-k 1)-v 3)) :
    ∃ a b c : E, ∀ D : IntermediateField ℚ E,
      k 1∈D → k 2∈D → a∈D → b∈D → c∈D →
      v 3∈D ∧ v 5∈D ∧ v 6∈D ∧ l 3∈D ∧ l 5∈D ∧ l 6∈D ∧ p 11∈D := by
  have two (D : IntermediateField ℚ E) : (2:E) ∈ D := by
    rw [show (2:E)=1+1 by ring]
    exact D.add_mem D.one_mem D.one_mem
  have aux (D : IntermediateField ℚ E) (K1 : k 1∈D) (K2 : k 2∈D)
      (A : v 6∈D) (B : v 5∈D) (F : l 6∈D) (G : l 5∈D) :
      v 3∈D ∧ l 3∈D := by
    rw [h,j]
    exact ⟨D.sub_mem (D.add_mem (D.mul_mem A K1) (D.mul_mem B K2))
      (D.mul_mem (D.mul_mem (two D) K2) K1),
      D.add_mem (D.mul_mem K2 G) (D.mul_mem K1 F)⟩
  rcases rank with ⟨ha,hb⟩|⟨t,hf,hg,he⟩
  · refine ⟨l 6,l 5,p 11,?_⟩
    intro D k1 k2 f g e
    have a : v 6 ∈ D := ha.symm ▸ D.mul_mem (two D) k2
    have b : v 5 ∈ D := hb.symm ▸ D.mul_mem (two D) k1
    obtain ⟨c,n⟩ := aux D k1 k2 a b f g
    exact ⟨c,b,a,n,g,f,e⟩
  refine ⟨v 6,v 5,t,?_⟩
  intro D k1 k2 a b u
  have f : l 6 ∈ D := hf.symm ▸ D.mul_mem u (D.sub_mem a (D.mul_mem (two D) k2))
  have g : l 5 ∈ D := hg.symm ▸ D.mul_mem u (D.sub_mem b (D.mul_mem (two D) k1))
  obtain ⟨c,n⟩ := aux D k1 k2 a b f g
  refine ⟨c,b,a,n,g,f,?_⟩
  have z := D.mul_mem u (D.sub_mem
    (D.mul_mem (D.mul_mem (two D) (D.sub_mem a k2)) (D.sub_mem b k1)) c)
  rw [←he] at z
  have q := D.sub_mem n z
  rwa [sub_sub_cancel] at q

#print axioms pole_three_scalars
#print axioms free_top_columns
#print axioms rank_at_pole
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
