import SecondPoleLinkBackwardLow

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000

variable {R : Type} [CommRing R] (g : Grade R)

theorem gen_sub {i : ℕ} {x y : R} (hx : g.pure i x) (hy : g.pure i y) :
    g.pure i (x-y) := by rw [sub_eq_add_neg];exact g.add hx (g.neg hy)

theorem gen_mul {i j : ℕ} {x y : R} (hx : g.pure i x) (hy : g.pure j y) :
    g.pure ((i+j)%4) (x*y) := g.period (by omega) (g.mul hx hy)

theorem gen_coeff {p : R[X]} (hp : g.Good p) (j : ℕ) :
    g.pure (j%4) (p.coeff j) := g.period (by omega) (hp j)

theorem gen_cancel {i : ℕ} {x y z : R} (hz : g.pure i z) (hx : g.pure i x)
    (h : z=x+y) : g.pure i y := by
  rw [h] at hz
  simpa only [add_sub_cancel_left] using gen_sub g hz hx

variable [Algebra ℚ R]

theorem gen_half (hr : ∀ c : ℚ, g.pure 0 (algebraMap ℚ R c))
    {i : ℕ} {x : R} (h : g.pure i (2*x)) : g.pure i x := by
  have h2 : algebraMap ℚ R (1/2)*2=1 := by
    rw [←map_ofNat (algebraMap ℚ R) 2,←map_mul]
    norm_num
  have hh := g.mul (hr (1/2)) h
  rw [←mul_assoc,h2,one_mul,zero_add] at hh
  exact hh

variable [Nontrivial R]

omit [Nontrivial R] [Algebra ℚ R] in
def LeadingCancel (g₀ : Grade R) (Y T : R[X]) : Prop :=
  let D := (vOf Y T).coeff 5+T.coeff 9
  let A := (vOf Y T).coeff 6+T.coeff 10
  (g.pure 2 (Y.coeff 22) ∧ g.pure 2 (Y.coeff 18) ∧
    (∀ x, g₀.pure 1 x → g.pure 3 (x*A) → g.pure 1 x) ∧
    (∀ x, g₀.pure 0 x → g.pure 2 (A*x) → g.pure 0 x)) ∨
  (g.pure 1 (Y.coeff 21) ∧ g.pure 1 (Y.coeff 17) ∧
    (∀ x, g₀.pure 2 x → g.pure 3 (x*D) → g.pure 2 x) ∧
    (∀ x, g₀.pure 0 x → g.pure 1 (D*x) → g.pure 0 x))

theorem backward_section (g₀ : Grade R) {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (hr : ∀ c : ℚ, g.pure 0 (algebraMap ℚ R c))
    (hU : g.Good (T4 Y w)) (hV : g.Good (vOf Y (sectionT Y w)))
    (hT : g₀.Good (sectionT Y w))
    (h19 : g.pure 3 (Y.coeff 19))
    (h11 : g.pure 3 ((pOf Y (sectionT Y w)).coeff 11))
    (h7 : g.pure 3 ((pOf Y (sectionT Y w)).coeff 7))
    (hsrc : LeadingCancel g g₀ Y (sectionT Y w)) :
    g.Good (sectionT Y w) ∧ g.pure 2 (Y.coeff 22) ∧ g.pure 1 (Y.coeff 21) := by
  let T := sectionT Y w
  let U := T4 Y w
  let V := vOf Y T
  let P := pOf Y T
  let B := U*U*V
  let A := V.coeff 6+T.coeff 10
  let D := V.coeff 5+T.coeff 9
  obtain ⟨y,z,h⟩ := fourth_rest Y w
  change T=U+(C y*X^2+C z*X) at h
  have ht : SectionOK Y w T := sectionT_ok hy w
  obtain ⟨e22,e21,e19⟩ := backward_window hy ht.cent (T4_center Y w) y z h
  have hB : g.Good B := g.good_mul (g.good_mul hU hU) hV
  have ha : g.pure 2 (T.coeff 10) := by
    rw [h,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
    norm_num [coeff_X_pow,coeff_X]
    exact gen_coeff g hU 10
  have hb : g.pure 1 (T.coeff 9) := by
    rw [h,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
    norm_num [coeff_X_pow,coeff_X]
    exact gen_coeff g hU 9
  have hd : g.pure 0 (T.coeff 8) := by
    rw [h,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
    norm_num [coeff_X_pow,coeff_X]
    exact gen_coeff g hU 8
  have hA : g.pure 2 A := g.add (gen_coeff g hV 6) ha
  have hD : g.pure 1 D := g.add (gen_coeff g hV 5) hb
  have h9 : g.pure 1 (P.coeff 9) := by
    rw [show P.coeff 9=V.coeff 6*P.coeff 11 by
      change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
      rw [ht.P9,ht.P11,mul_assoc]]
    exact gen_mul g (gen_coeff g hV 6) h11
  have h10 : g.pure 2 (P.coeff 10) := by rw [show P.coeff 10=0 from ht.P10];exact g.zero _
  have h2 : g.pure 0 (2:R) := by rw [←map_ofNat (algebraMap ℚ R) 2];exact hr _
  have hmix : g.pure 3 (y*D+z*A) := by
    apply gen_half g hr
    refine gen_cancel g h19 (g.add (g.add (g.add (g.add (gen_coeff g hB 19)
      (gen_mul g hd h11)) (gen_mul g hb h10)) (gen_mul g ha h9)) h7) ?_
    unfold D A
    linear_combination e19
  have hU2 : U.coeff 2=0 := by
    simp [U,T4,T3,T2,T1,T0,fixP,fixL,coeff_C_mul,coeff_X_pow]
  have hU1 : U.coeff 1=0 := by
    simp [U,T4,T3,T2,T1,T0,fixP,fixL,coeff_C_mul,coeff_X_pow]
  have hY0 : g₀.pure 2 y := by
    have h' : T.coeff 2=y := by rw [h];norm_num [hU2,coeff_C_mul,coeff_X_pow,coeff_X]
    rw [←h'];exact hT 2
  have hZ0 : g₀.pure 1 z := by
    have h' : T.coeff 1=z := by rw [h];norm_num [hU1,coeff_C_mul,coeff_X_pow]
    rw [←h'];exact hT 1
  obtain ⟨hY,hZ⟩ : g.pure 2 y ∧ g.pure 1 z := by
    rcases hsrc with ⟨h22,_,hleft,_⟩|⟨h21,_,hright,_⟩
    · have hY : g.pure 2 y := gen_half g hr
        (gen_cancel g h22 (g.add (gen_coeff g hB 22) h10) (by linear_combination e22))
      exact ⟨hY,hleft z hZ0 (gen_cancel g hmix (gen_mul g hY hD) rfl)⟩
    have hZ : g.pure 1 z := gen_half g hr (gen_cancel g h21
      (g.add (g.add (gen_coeff g hB 21) (gen_mul g ha h11)) h9) (by linear_combination e21))
    exact ⟨hright y hY0 (gen_cancel g hmix (gen_mul g hZ hA) (add_comm _ _)),hZ⟩
  refine ⟨?_,?_,?_⟩
  · change g.Good T
    rw [h]
    exact g.good_add hU (g.good_add (g.mono hY) (by simpa only [pow_one] using g.mono hZ))
  · rw [e22]
    exact g.add (g.add (gen_coeff g hB 22) (gen_mul g h2 hY)) h10
  rw [e21]
  exact g.add (g.add (g.add (gen_coeff g hB 21) (gen_mul g h2 hZ)) (gen_mul g ha h11)) h9

#print axioms gen_sub
#print axioms gen_mul
#print axioms gen_coeff
#print axioms gen_cancel
#print axioms gen_half
#print axioms LeadingCancel
#print axioms backward_section

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
