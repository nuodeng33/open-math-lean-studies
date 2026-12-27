import FirstPoleWideGrade
import FirstPoleDirection

/-! Calculate the seventh projected coefficient of the constant column and prove that its leading odd residue vanishes. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
theorem seventh_exact (T V W L P O : K[X]) (z d b : K)
    (hv : Centered V 8) (hw : Centered W 4) (hl : L.natDegree≤6) :
    let B := offset d b
    let J := twist V P b
    cut V 7 (base T V W L P O z d b) =
      z^2*O.coeff 7-z*((W+B)*P).coeff 7-
       (L.coeff 3+W.coeff 2*L.coeff 5+W.coeff 1*L.coeff 6+2*b*L.coeff 6)+
       (b^2*V.coeff 5+2*d*b*V.coeff 6)-
       (z*(T*J).coeff 7-P.coeff 11) := by
  intro B J
  have v7 : V.coeff 7=0 := hv.prev (by decide)
  have w3 : W.coeff 3=0 := hw.prev (by decide)
  have l7 : L.coeff 7=0 := coeff_eq_zero_above hl (by decide)
  have w7 : W.coeff 7=0 := coeff_eq_zero_above hw.degree.le (by decide)
  have raw : (W*L).coeff 7=L.coeff 3+W.coeff 2*L.coeff 5+W.coeff 1*L.coeff 6 := by
    rw [SecondPole.coeff_window hw.degree.le hl 7 (by decide)]
    norm_num [SecondPole.divWindow,hw.top,w3]
    ring
  have bl : (B*L).coeff 7=b*L.coeff 6 := by
    unfold B offset
    rw [add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul,l7,mul_zero,add_zero]
    change b*(X*L).coeff (6+1)=_
    rw [coeff_X_mul]
  have bv : (B*B*V).coeff 7=b^2*V.coeff 5+2*d*b*V.coeff 6 := by
    have e : B*B*V=C (b^2)*(X^2*V)+C (2*d*b)*(X^1*V)+C (d^2)*V := by
      unfold B offset
      simp only [map_mul,map_pow,map_ofNat]
      ring
    rw [e,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,v7,mul_zero,
      add_zero,coeff_X_pow_mul',ite_eq_left (by decide),coeff_X_pow_mul',ite_eq_left (by decide)]
  have wj : ((W+B)*J).coeff 7= -P.coeff 11 := by
    have e : (W+B)*J=C (-(P.coeff 11))*(X^3*(W+B))+
        C (-(P.coeff 8-V.coeff 5*P.coeff 11)-b*P.coeff 11)*(W+B) := by
      unfold J twist
      ring
    have lo : B.natDegree≤1 := by unfold B offset; compute_degree!
    rw [e,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by decide)]
    change -(P.coeff 11)*(W+B).coeff 4+_=_
    rw [coeff_add,coeff_add,hw.top,w7,coeff_eq_zero_above lo (by decide : 1 < 4),
      coeff_eq_zero_above lo (by decide : 1 < 7)]
    ring
  have wl : (W+2*B)*L=W*L+C 2*(B*L) := by rw [map_ofNat,add_mul,mul_assoc]
  have tj : (C z*T+(W+B))*J=C z*(T*J)+(W+B)*J := by rw [add_mul,mul_assoc]
  change cut V 7 (C (z^2)*O-C z*((W+B)*P)-(W+2*B)*L+B*B*V-(C z*T+(W+B))*J)=_
  rw [cut,v7,mul_zero,sub_zero,wl,tj]
  simp only [coeff_sub,coeff_add,coeff_C_mul,raw,bl,bv,wj]
  ring

#print axioms seventh_exact
end

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u : Γ}

variable {T V W L P O : K[X]} {t c s r : K}

theorem Integral.products (a : Integral v u T V W L P O) (hu : u≤1)
    {d b : K} (hd : v d≤1) (hb : v b≤u) :
    let g := parityGrade v u
    g.Good ((W+offset d b)*P) ∧ g.Good (T*twist V P b) := by
  obtain ⟨hg,hv,hw,_,hp,_⟩ := a
  let g := parityGrade v u
  have he : g.pure 11 (P.coeff 11) := hp 11
  have hr1 : g.pure 1 b := ⟨hb.trans hu,fun _ => hb⟩
  have ed : g.pure 0 d := ⟨hd, fun h => False.elim (by omega)⟩
  have hB : g.Good (offset d b) :=
    g.good_add (by simpa only [pow_one] using g.mono hr1) (g.constant ed)
  have jc : g.pure 0 (-(P.coeff 8-V.coeff 5*P.coeff 11)-b*P.coeff 11) := by
    have w : g.pure 0 (P.coeff 8) := g.period (by decide) (hp 8)
    have m : g.pure 0 (V.coeff 5*P.coeff 11) := g.period (by decide) (g.mul (hv 5) he)
    have c : g.pure 0 (b*P.coeff 11) := g.period (by decide) (g.mul hr1 he)
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact g.add (g.neg (g.add w (g.neg m))) (g.neg c)
  have j3 : g.pure 3 (-(P.coeff 11)) := g.period (by decide) (g.neg he)
  have hJ : g.Good (twist V P b) := g.good_add (g.mono j3) (g.constant jc)
  exact ⟨g.good_mul (g.good_add hw hB) hp,g.good_mul hg hJ⟩

variable {A : ValuationSubring K} {τ z d b : K}

theorem seventh_base (a : Integral A.valuation (A.valuation τ) T V W L P O)
    (hn : τ≠0) (hu : A.valuation τ≤1) (hz : A.valuation z<1)
    (hd : A.valuation d≤1) (hb : A.valuation (b/τ)<1)
    (hv : Centered V 8) (hw : Centered W 4) (hl : L.natDegree≤6)
    (g : A.valuation (L.coeff 5/τ)<1) (j : A.valuation (L.coeff 3/τ)<1)
    (w : A.valuation (W.coeff 1/τ)<1) (p : A.valuation (P.coeff 11/τ)<1) :
    reads A (cut V 7 (base T V W L P O z d b)/τ) 0 := by
  have hbb : A.valuation b ≤ A.valuation τ := by
    rw [map_div₀] at hb
    exact ((div_lt_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr hn))).mp hb).le
  obtain ⟨wp,tj⟩ := a.products hu hd hbb
  have o : reads A (O.coeff 7/τ) (view A τ O 7) := reads.odd hn a.o (by decide)
  have u := reads.odd (i:=7) hn wp (by decide)
  have v := reads.odd (i:=7) hn tj (by decide)
  have zz := reads.of_lt hz
  have z0 := ((zz.mul zz).mul o).sub (zz.mul u)
  have f := reads.of_le (a.l 6).1
  have y := reads.of_lt hb
  have k := (((reads.of_lt j).add ((reads.of_le (a.w 2).1).mul
    (reads.of_lt g))).add ((reads.of_lt w).mul f)).add (y.twice.mul f)
  have bh := reads.of_le (hbb.trans hu)
  have x := ((y.mul bh).mul (reads.of_le (a.v0 5).1)).add
    (((reads.of_le hd).twice.mul y).mul (reads.of_le (a.v0 6).1))
  have m := ((z0.sub k).add x).sub ((zz.mul v).sub (reads.of_lt p))
  simp only [zero_mul,mul_zero,zero_add,sub_zero] at m
  rw [seventh_exact _ _ _ _ _ _ _ _ _ hv hw hl]
  convert m using 1
  ring

#print axioms Integral.products
#print axioms seventh_base
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
