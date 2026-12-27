import SecondPoleLinkAbove

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 17000
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R] (g : Grade R)

/-- Recover the missing shifted slot 23 by the degree-three component of
L. This uses no formula for the target outside its known upper slots. -/
theorem recover_section {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (hr : ∀ c : ℚ, g.pure 0 (algebraMap ℚ R c))
    (h : Above g Y 24)
    (ha : g.pure 2 w.a) (hb : g.pure 1 w.b) (hd : g.pure 0 w.d)
    (hf : g.pure 2 w.f) (hg : g.pure 1 w.g)
    (h22 : g.pure 22 (Y.coeff 22)) (h21 : g.pure 21 (Y.coeff 21))
    (he : g.pure 3 ((pOf Y (sectionT Y w)).coeff 11))
    (hj : let T := sectionT Y w
          let W := wOf Y T
          g.pure 3 ((lOf Y T).coeff 3-W.coeff 1*w.f-W.coeff 2*w.g)) :
    Above g Y 21 ∧ g.Good (sectionT Y w) := by
  have fix {T : R[X]} {i : ℕ} {a : R} (ht : Centered T 12) (ht' : g.Good T)
      (ha : g.pure i a) : g.Good (fixL Y T i a) := by
    apply g.good_add ht'
    apply g.mono
    unfold third
    rw [sub_eq_add_neg]
    simpa only [zero_add] using g.mul (hr (1/3)) (g.add ha (g.neg (h.l hy ht' ht i)))
  have h₀ : g.Good (T0 w) :=
    g.good_add (g.good_add (g.good_add (g.high (by decide))
      (g.mono (g.period (by decide) ha))) (g.mono (g.period (by decide) hb)))
      (g.mono (g.period (by decide) hd))
  have h₁ : g.Good (T1 Y w) := fix (T0_center w) h₀ (g.zero 7)
  have h₂ : g.Good (T2 Y w) := fix (T1_center Y w) h₁ (g.period (by decide : 2%4=6%4) hf)
  have h₃ : g.Good (T3 Y w) := fix (T2_center Y w) h₂ (g.period (by decide : 1%4=5%4) hg)
  have hv := h.v h₃ (T3_center Y w)
  have hw : g.Good (wOf Y (T3 Y w)) :=
    (g.good_div_mod _ _ h₃ hv (v_top hy (T3_center Y w)).monic
      (by rw [(v_top hy (T3_center Y w)).degree])).1
  have hw' : g.Good (wOf Y (sectionT Y w)) := by
    rw [sectionT,fixP_w hy (T5_center Y w) (by decide),T5,
      fixP_w hy (T4_center Y w) (by decide),T4,fixP_w hy (T3_center Y w) (by decide)]
    exact hw
  have hl : g.pure 3 ((lOf Y (sectionT Y w)).coeff 3) := by
    dsimp only at hj
    have hx := g.add (g.add hj (g.mul (hw' 2) hg)) (g.mul (hw' 1) hf)
    rwa [sub_add_cancel,sub_add_cancel] at hx
  rw [sectionT,fixP_Lkeep hy (T5_center Y w) (by decide) (by decide),T5,
    fixP_Lkeep hy (T4_center Y w) (by decide) (by decide)] at hl
  rw [sectionT,fixP_keep hy (T5_center Y w) (by decide) (by decide),T5,
    fixP_keep hy (T4_center Y w) (by decide) (by decide)] at he
  have hv4 : vOf Y (T4 Y w)=vOf Y (T3 Y w) := fixP_v hy (T3_center Y w) (by decide) _
  have hw4 : wOf Y (T4 Y w)=wOf Y (T3 Y w) := fixP_w hy (T3_center Y w) (by decide) _
  have ht4 : g.pure 3 ((T4 Y w).coeff 3) := by
    have hh : lOf Y (T4 Y w)+vOf Y (T4 Y w)*wOf Y (T4 Y w)=T4 Y w := modByMonic_add_div _ _
    have hs := congrArg (fun p : R[X] => p.coeff 3) hh
    change ((lOf Y (T4 Y w)+vOf Y (T4 Y w)*wOf Y (T4 Y w)).coeff 3)=(T4 Y w).coeff 3 at hs
    rw [coeff_add,hv4,hw4] at hs
    rw [←hs]
    exact g.add hl (g.good_mul hv hw 3)
  have h₄ : g.Good (T4 Y w) := by
    intro i
    by_cases hi : i=3
    · exact hi.symm ▸ ht4
    rw [T4,fixP,coeff_add,coeff_C_mul,coeff_X_pow,ite_eq_right hi,mul_zero,add_zero]
    exact h₃ i
  have hQ : Above g (Y/ₘT4 Y w) 12 :=
    h.quotient h₄ (T4_center Y w) (by decide) (by decide)
  have hQ' : g.pure 11 ((Y/ₘT4 Y w).coeff 11) := by
    have hh : pOf Y (T4 Y w)+(T4 Y w)*vOf Y (T4 Y w)=Y/ₘT4 Y w := modByMonic_add_div _ _
    have hs := congrArg (fun p : R[X] => p.coeff 11) hh
    change ((pOf Y (T4 Y w)+T4 Y w*vOf Y (T4 Y w)).coeff 11)=(Y/ₘT4 Y w).coeff 11 at hs
    rw [coeff_add,hv4] at hs
    rw [←hs]
    exact g.add (g.period (by decide) he) (g.good_mul h₄ hv 11)
  have h23 : Above g Y 23 :=
    (hQ.lower (k:=11) hQ').recover h₄ (T4_center Y w) (by decide)
  have h21' : Above g Y 21 := (h23.lower (k:=22) h22).lower h21
  have h5 : g.Good (T5 Y w) := by
    apply g.good_add h₄
    apply g.mono
    unfold half
    rw [sub_zero]
    have hp : g.pure 10 ((pOf Y (T4 Y w)).coeff 10) :=
      (h21'.weaken (by decide : 21≤10+12)).pCoeff (by decide) h₄ (T4_center Y w)
    exact g.mul (hr (1/2)) (g.period (j:=2) (by decide) hp)
  refine ⟨h21',g.good_add h5 (g.mono ?_)⟩
  unfold half
  rw [sub_eq_add_neg]
  have hp : g.pure 9 ((pOf Y (T5 Y w)).coeff 9) :=
    h21'.pCoeff (k:=9) (by decide) h5 (T5_center Y w)
  have hx : g.pure 3 (w.x*hOf Y (T3 Y w)) := by
    rw [show (pOf Y (T4 Y w)).coeff 11=w.x*hOf Y (T3 Y w) from
      fixP_exact hy (T3_center Y w) (by decide) _] at he
    exact he
  rw [mul_assoc ((vOf Y (T3 Y w)).coeff 6) w.x]
  exact g.mul (hr (1/2)) (g.add (g.period (j:=1) (by decide) hp)
    (g.neg (g.period (j:=1) (by decide) (g.mul (hv 6) hx))))

#print axioms recover_section

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
