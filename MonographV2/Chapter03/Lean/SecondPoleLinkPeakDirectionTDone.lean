import SecondPoleLinkPeakDirectionTDescent

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 380000
set_option maxRecDepth 2000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


open TCorner
open MultiplicationBudget.BReflection.Balanced (ground_iff hasPole)

variable {K Γ : Type} [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {A L : K} {z : Fin 11→K}
    [CharP (ResidueField V.valuationSubring) 31]

theorem TCorner.Input.reject {y : Fin 11→K} {v β : K}
    (h : Input L v β y) (bound : ∀ i,V (y i)≤1) (l : V L<1)
    (d : V (y 0)<1) (f : V (y 2)<1) (s : V (y 5)<1)
    (w : V (y 7)<1) (g : V (y 9)<1) (r : V (y 10)<1)
    (small : V v<1) (nz : L≠0) (m : avoids V (L/y 0) 3) : False := by
  have smallX := beta_small h bound l d f s w g r
  let x := vector L y v β
  have bx (i : Fin 13) : V (x i)≤1 := by
    fin_cases i
    · exact (map_one V).le
    · exact l.le
    · exact d.le
    · exact smallX.le
    · exact f.le
    · exact bound 3
    · exact bound 4
    · exact s.le
    · exact small.le
    · exact w.le
    · exact bound 8
    · exact g.le
    exact r.le
  have sm (i : Fin 13) (u : 0<weights i) : V (x i)<1 := by
    fin_cases i
    · exact absurd u (by decide)
    · exact l
    · exact d
    · exact smallX
    · exact f
    · exact absurd u (by decide)
    · exact absurd u (by decide)
    · exact s
    · exact small
    · exact w
    · exact absurd u (by decide)
    · exact g
    · exact r
  obtain ⟨q⟩ := scale_positive V weights x bx sm ⟨1,by decide,nz⟩
  exact h.check.stop q (protected_ratio q m)

#print axioms TCorner.Input.reject

theorem Chart.no_t_bound (p : Chart V A L z 0 (some 2) 1)
    (c : hasPole V (z 6)=true) (hd : picture V z 0=0) (hf : picture V z 2=0)
    (hg : picture V z 9=0) (hr : picture V z 10=0) (hs : picture V z 5=0) : False := by
  have d := (ground_iff V (p.bound 0 (by decide) (by decide))).mp (show ground V (z 0)=0 from hd)
  have f := (ground_iff V (p.bound 2 (by decide) (by decide))).mp (show ground V (z 2)=0 from hf)
  have g := (ground_iff V (p.bound 9 (by decide) (by decide))).mp (show ground V (z 9)=0 from hg)
  have r := (ground_iff V (p.bound 10 (by decide) (by decide))).mp (show ground V (z 10)=0 from hr)
  have s := (ground_iff V (p.bound 5 (by decide) (by decide))).mp (show ground V (z 5)=0 from hs)
  have w : V (z 7)<1 := p.od.prior 0 (by decide)
  have t : z 3=1 := p.tp.2.one
  have b : z 8=1 := p.od.one
  have l : V L<1 := p.tp.1
  have a : A=1 := p.md.one
  have large : 1<V (z 6) := of_decide_eq_true c
  have nz := (map_ne_zero V).mp (zero_lt_one.trans large).ne'
  let v := (z 6)⁻¹
  let β := z 6*z 1
  let y := strip z
  have small : V v<1 := by
    rw [show v=(z 6)⁻¹ from rfl,map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans large)).mpr large
  have uy : y 4=0 := by
    change 1*(0*z 4)=0
    rw [zero_mul,mul_zero]
  have cy : y 6=0 := zero_mul _
  have bound (i : Fin 11) : V (y i)≤1 := by
    fin_cases i
    · exact d.le
    · exact p.bound 1 (by decide) (by decide)
    · exact f.le
    · exact p.bound 3 (by decide) (by decide)
    · change V (y 4)≤1;rw [uy,map_zero];exact zero_le
    · exact s.le
    · change V (y 6)≤1;rw [cy,map_zero];exact zero_le
    · exact w.le
    · exact p.bound 8 (by decide) (by decide)
    · exact g.le
    exact r.le
  have h : Input L v β y := exact_t L z (fun j=>(congrArg (fun i=>liftRow i L z j) a).symm.trans (p.eq j)) t b nz
  have m := p.tests.three
  rw [a,one_pow,mul_one] at m
  exact TCorner.Input.reject h bound l d f s w g r small p.l0 m

#print axioms Chart.no_t_bound

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31

