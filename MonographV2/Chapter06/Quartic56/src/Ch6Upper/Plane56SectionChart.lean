import Ch6Upper.CubicLineCharts
import Ch6Upper.Plane56Trace

/-! The actual order of pivots in the cubic chart. The sixth multiplication
has two operands of degree twelve, but subtraction of the preceding product
reveals degree twenty. Recording just the product degrees would miss this. -/
namespace Ch6Upper.Plane56.Intervals.Chart39
open Polynomial MultiplicationBudget Ch6Upper.CubicLine Ch6Upper.Dyadic224
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 22000

def pivots : List Word.Step :=
  [(1,1,2),(2,2,4),(4,4,8),(8,4,12),(12,12,24),(12,12,20),(24,20,44),(44,12,56)]

private theorem cMem {V : Space ℝ} (a : ℝ) {p : ℝ[X]} (hp : p ∈ V) : C a * p ∈ V := by
  rw [← smul_eq_C_mul]
  exact V.smul_mem a hp

private theorem lowerC {p : ℝ[X]} {d : ℕ} (a : ℝ) (h : p.natDegree ≤ d) :
    (C a * p).natDegree ≤ d := by
  rw [← smul_eq_C_mul]
  exact (natDegree_smul_le a p).trans h

private theorem plusC {p q : ℝ[X]} {d : ℕ} (a : ℝ) (dp : p.natDegree = d)
    (hq : q.natDegree < d) : (p + C a * q).natDegree = d :=
  (natDegree_add_eq_left_of_natDegree_lt
    ((lt_of_le_of_lt (lowerC a le_rfl) hq).trans_eq dp.symm)).trans dp

private theorem times {p q : ℝ[X]} {d e : ℕ} (dp : p.natDegree = d)
    (dq : q.natDegree = e) (hd : 0 < d) (he : 0 < e) :
    (p*q).natDegree = d+e := by
  rw [natDegree_mul (ne_zero_of_natDegree_gt (hd.trans_eq dp.symm))
    (ne_zero_of_natDegree_gt (he.trans_eq dq.symm)),dp,dq]

private theorem deg4 (a b : ℝ) :
    (X^4 + C a * X^2 + C b * X).natDegree = 4 :=
  plusC b (plusC a (natDegree_X_pow 4) (by simp)) (by simp)

private theorem degH (z : VecN 55) : (cH z (by decide)).natDegree = 8 := by
  unfold cH
  exact plusC _ (plusC _ (plusC _ (plusC _ (plusC _ (plusC _ (natDegree_X_pow 8)
    (by simp)) (by simp)) (by simp)) (by simp)) (by simp)) (by simp)

private theorem degT (z : VecN 55) : (cT z (by decide)).natDegree = 12 :=
  times (degH z) (deg4 _ _) (by decide) (by decide)

private theorem prefix_four (z : VecN 55) :
    ∃ V : Space ℝ, (∀ (l : List Word.Step) (p : ℝ[X]),
      Word.Trace V l p →
        Word.Trace (inputs ℝ) ([(1,1,2),(2,2,4),(4,4,8),(8,4,12)] ++ l) p) ∧
      Word.Covered V {12,8,4,2,0,1} ∧
      (1 : ℝ[X]) ∈ V ∧ X ∈ V ∧ X^2 ∈ V ∧ X^4 ∈ V ∧ cH z (by decide) ∈ V ∧
      cT z (by decide) ∈ V := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := cH_real_factorization (z 2) (z 3) (z 4) (z 5) (z 6) (z 7)
  let V₁ := inputs ℝ ⊔ Submodule.span ℝ {(X : ℝ[X])*X}
  let V₂ := V₁ ⊔ Submodule.span ℝ {(X : ℝ[X])^2 * X^2}
  have h1 : (1 : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have hx : (X : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have h2 : (X : ℝ[X])^2 ∈ V₁ := by
    rw [sq]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have h4 : (X : ℝ[X])^4 ∈ V₂ := by
    rw [show (X : ℝ[X])^4 = X^2 * X^2 by ring]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hx' : (X : ℝ[X]) ∈ V₂ := Submodule.mem_sup_left (Submodule.mem_sup_left hx)
  have h2' : (X : ℝ[X])^2 ∈ V₂ := Submodule.mem_sup_left h2
  let F := X^4 + C a * X^2 + C b * X
  let G := X^4 + C c * X^2 + C d * X
  have hF : F ∈ V₂ := V₂.add_mem (V₂.add_mem h4 (cMem _ h2')) (cMem _ hx')
  have hG : G ∈ V₂ := V₂.add_mem (V₂.add_mem h4 (cMem _ h2')) (cMem _ hx')
  let V₃ := V₂ ⊔ Submodule.span ℝ {F*G}
  have x3 : (X : ℝ[X]) ∈ V₃ := Submodule.mem_sup_left hx'
  have q3 : (X : ℝ[X])^2 ∈ V₃ := Submodule.mem_sup_left h2'
  have t3 : (X : ℝ[X])^4 ∈ V₃ := Submodule.mem_sup_left h4
  have hH : cH z (by decide) ∈ V₃ := by
    rw [show cH z (by decide) = F*G + C e * X^4 + C f * X^2 + C g * X from h]
    exact V₃.add_mem (V₃.add_mem (V₃.add_mem
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      (cMem _ t3)) (cMem _ q3)) (cMem _ x3)
  have hL : cL z (by decide) (by decide) ∈ V₃ :=
    V₃.add_mem (V₃.add_mem t3 (cMem _ q3)) (cMem _ x3)
  let V₄ := V₃ ⊔ Submodule.span ℝ {cT z (by decide)}
  have hT : cT z (by decide) ∈ V₄ := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have c1 := Word.grow Word.initial (by decide : 2 ∉ ({0,1} : Finset ℕ)) h2 (natDegree_X_pow 2)
  have c2 := Word.grow c1 (by decide : 4 ∉ ({2,0,1} : Finset ℕ)) h4 (natDegree_X_pow 4)
  have c3 := Word.grow c2 (by decide : 8 ∉ ({4,2,0,1} : Finset ℕ)) hH (degH z)
  have c4 := Word.grow c3 (by decide : 12 ∉ ({8,4,2,0,1} : Finset ℕ)) hT (degT z)
  refine ⟨V₄,?_,c4,Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.mem_sup_left (Submodule.mem_sup_left h1))),Submodule.mem_sup_left x3,
    Submodule.mem_sup_left q3,Submodule.mem_sup_left t3,Submodule.mem_sup_left hH,hT⟩
  intro l p rest
  exact Word.step Word.initial (by decide) hx hx natDegree_X natDegree_X h2 (natDegree_X_pow 2)
    fun _ => Word.step c1 (by decide) h2 h2 (natDegree_X_pow 2) (natDegree_X_pow 2) h4
      (natDegree_X_pow 4) fun _ => Word.step c2 (by decide) hF hG (deg4 a b) (deg4 c d)
        hH (degH z) fun _ => Word.step c3 (by decide) hH hL (degH z) (deg4 _ _) hT (degT z)
          fun _ => rest

private theorem degM (z : VecN 55) : (cM z (by decide)).natDegree = 12 := by
  unfold cM
  exact plusC _ (plusC _ (plusC _ (plusC _ (degT z) (by rw [degH];decide))
    (by simp)) (by simp)) (by simp)

private theorem degR (z : VecN 55) : (cR z (by decide)).natDegree = 8 := by
  unfold cR
  exact plusC _ (plusC _ (plusC _ (degH z) (by simp)) (by simp)) (by simp)

private theorem small (z : VecN 55) (a b c d : ℝ) :
    (C a * cH z (by decide) + C b * X^4 + C c * X^2 + C d * X).natDegree ≤ 8 :=
  natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (lowerC a (degH z).le) (lowerC b (by simp)))
    (lowerC c (by simp))) (lowerC d (by simp))

private theorem degAB (z : VecN 55) :
    (cA z (by decide)).natDegree = 24 ∧ (cB z (by decide)).natDegree = 20 := by
  have hN : (cN z (by decide)).natDegree ≤ 8 := small z _ _ _ _
  have hK : (cK z (by decide)).natDegree ≤ 8 := small z _ _ _ _
  have square {p : ℝ[X]} (h : p.natDegree ≤ 8) : (p^2).natDegree ≤ 16 := by
    rw [sq]
    exact natDegree_mul_le.trans (add_le_add h h)
  constructor
  · unfold cA
    have fst : ((cM z (by decide))^2-(cN z (by decide))^2).natDegree = 24 := by
      have hm : ((cM z (by decide))^2).natDegree = 24 := by rw [natDegree_pow,degM]
      exact (natDegree_sub_eq_left_of_natDegree_lt (by have := square hN; omega)).trans hm
    apply plusC _ fst
    have lt := natDegree_sub_le_of_le (square (degR z).le) (square hK)
    exact lt.trans_lt (by decide)
  · unfold cB
    have hp := times (degM z) (degR z) (by decide) (by decide)
    have hq := natDegree_mul_le.trans (add_le_add hN hK)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans hp

private theorem plusDeg {p q : ℝ[X]} (dp : p.natDegree = 12)
    (dq : q.natDegree ≤ 8) : (p+q).natDegree = 12 :=
  (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dp

private theorem minusDeg {p q : ℝ[X]} (dp : p.natDegree = 12)
    (dq : q.natDegree ≤ 8) : (p-q).natDegree = 12 :=
  (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans dp

private theorem prefix_six (z : VecN 55) (hk : 0 < z 23) :
    ∃ V : Space ℝ, (∀ (l : List Word.Step) (p : ℝ[X]),
      Word.Trace V l p → Word.Trace (inputs ℝ)
        ([(1,1,2),(2,2,4),(4,4,8),(8,4,12),(12,12,24),(12,12,20)] ++ l) p) ∧
      Word.Covered V {20,24,12,8,4,2,0,1} ∧
      (1 : ℝ[X]) ∈ V ∧ X ∈ V ∧ X^2 ∈ V ∧ X^4 ∈ V ∧ cH z (by decide) ∈ V ∧
      cT z (by decide) ∈ V ∧ cA z (by decide) ∈ V ∧ cB z (by decide) ∈ V := by
  obtain ⟨V,w,h4,h1,hx,hq,ht,hH,hT⟩ := prefix_four z
  have m : cM z (by decide) ∈ V :=
    V.add_mem (V.add_mem (V.add_mem (V.add_mem hT (cMem _ hH)) (cMem _ ht)) (cMem _ hq)) (cMem _ hx)
  have r : cR z (by decide) ∈ V :=
    V.add_mem (V.add_mem (V.add_mem hH (cMem _ ht)) (cMem _ hq)) (cMem _ hx)
  have n : cN z (by decide) ∈ V :=
    V.add_mem (V.add_mem (V.add_mem (cMem _ hH) (cMem _ ht)) (cMem _ hq)) (cMem _ hx)
  have k : cK z (by decide) ∈ V :=
    V.add_mem (V.add_mem (V.add_mem (cMem _ hH) (cMem _ ht)) (cMem _ hq)) (cMem _ hx)
  let t := Real.sqrt (z 23)
  have nz : t ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  let F := cM z (by decide) + cN z (by decide) + C t * (cR z (by decide) + cK z (by decide))
  let G := cM z (by decide) - cN z (by decide) + C t * (cR z (by decide) - cK z (by decide))
  let U := cM z (by decide) + cN z (by decide) - C t * (cR z (by decide) + cK z (by decide))
  let W := cM z (by decide) - cN z (by decide) - C t * (cR z (by decide) - cK z (by decide))
  let V₅ := V ⊔ Submodule.span ℝ {F*G}
  let V₆ := V₅ ⊔ Submodule.span ℝ {U*W}
  have mF : F ∈ V := V.add_mem (V.add_mem m n) (cMem t (V.add_mem r k))
  have mG : G ∈ V := V.add_mem (V.sub_mem m n) (cMem t (V.sub_mem r k))
  have mU : U ∈ V₅ := Submodule.mem_sup_left (V.sub_mem (V.add_mem m n) (cMem t (V.add_mem r k)))
  have mW : W ∈ V₅ := Submodule.mem_sup_left (V.sub_mem (V.sub_mem m n) (cMem t (V.sub_mem r k)))
  have dn : (cN z (by decide)).natDegree ≤ 8 := small z _ _ _ _
  have dk : (cK z (by decide)).natDegree ≤ 8 := small z _ _ _ _
  have dp := lowerC t (natDegree_add_le_of_degree_le (degR z).le dk)
  have dm := lowerC t (natDegree_sub_le_of_le (degR z).le dk)
  have dF : F.natDegree = 12 := plusDeg (plusDeg (degM z) dn) dp
  have dG : G.natDegree = 12 := plusDeg (minusDeg (degM z) dn) dm
  have dU : U.natDegree = 12 := minusDeg (plusDeg (degM z) dn) dp
  have dW : W.natDegree = 12 := minusDeg (minusDeg (degM z) dn) dm
  have mP : F*G ∈ V₅ := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have mQ : U*W ∈ V₆ := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have dP : (F*G).natDegree = 24 := times dF dG (by decide) (by decide)
  have mA : cA z (by decide) ∈ V₆ := by
    have e : cA z (by decide) = C (1 / 2 : ℝ) * (F*G + U*W) := by
      have hs : C t * C t = C (z 23) := by rw [← C_mul,show t*t = z 23 from Real.mul_self_sqrt hk.le]
      have h2 : C (1 / 2 : ℝ) * (2 : ℝ[X]) = 1 := by rw [← C_ofNat,← C_mul];norm_num
      change cM z (by decide) ^ 2 - cN z (by decide) ^ 2 + C (z 23) *
        (cR z (by decide) ^ 2 - cK z (by decide) ^ 2) = _
      rw [← hs]
      dsimp only [F,G,U,W]
      linear_combination -(cM z (by decide) ^ 2 - cN z (by decide) ^ 2 +
        C t * C t * (cR z (by decide) ^ 2 - cK z (by decide) ^ 2)) * h2
    rw [e]
    exact cMem _ (V₆.add_mem (Submodule.mem_sup_left mP) mQ)
  have mB : cB z (by decide) ∈ V₆ := by
    have e : cB z (by decide) = C (1 / (4*t) : ℝ) * (F*G - U*W) := by
      have h4t : C (1 / (4*t) : ℝ) * (4 * C t) = 1 := by
        rw [← C_ofNat,← C_mul,← C_mul,one_div,inv_mul_cancel₀ (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) nz),C_1]
      dsimp only [cB,F,G,U,W]
      linear_combination -(cM z (by decide) * cR z (by decide) -
        cN z (by decide) * cK z (by decide)) * h4t
    rw [e]
    exact cMem _ (V₆.sub_mem (Submodule.mem_sup_left mP) mQ)
  have h5 := Word.grow h4 (by decide : 24 ∉ ({12,8,4,2,0,1} : Finset ℕ)) mP dP
  have h6 := Word.grow h5 (by decide : 20 ∉ ({24,12,8,4,2,0,1} : Finset ℕ)) mB (degAB z).2
  have lift {p : ℝ[X]} (hp : p ∈ V) : p ∈ V₆ := Submodule.mem_sup_left (Submodule.mem_sup_left hp)
  refine ⟨V₆,?_,h6,lift h1,lift hx,lift hq,lift ht,lift hH,lift hT,mA,mB⟩
  intro l p rest
  exact w ((12,12,24)::(12,12,20)::l) p
    (Word.step h4 (by decide) mF mG dF dG mP dP fun _ =>
      Word.step h5 (by decide) mU mW dU dW mB (degAB z).2 fun _ => rest)

theorem chart_trace (z : VecN 55) (hk : 0 < z 23) :
    Word.Trace (inputs ℝ) pivots (cubic8Poly z) := by
  obtain ⟨V,w,h6,h1,hx,hq,ht,hH,hT,hA,hB⟩ := prefix_six z hk
  let H := cH z (by decide)
  let T := cT z (by decide)
  let A := cA z (by decide)
  let B := cB z (by decide)
  let F := A + C (z 24)*X + C (z 25)*X^2 + C (z 26)*X^4 + C (z 27)*H + C (z 28)*T + C (z 29)*B
  let G := B + C (z 30)*X + C (z 31)*X^2 + C (z 32)*X^4 + C (z 33)*H + C (z 34)*T
  let Z := F*G
  let P := Z + C (z 35)*X + C (z 36)*X^2 + C (z 37)*X^4 +
    C (z 38)*H + C (z 39)*T + C (z 40)*B + C (z 41)*A
  let Q := T + C (z 42)*X + C (z 43)*X^2 + C (z 44)*X^4 + C (z 45)*H
  let V₇ := V ⊔ Submodule.span ℝ {Z}
  let V₈ := V₇ ⊔ Submodule.span ℝ {P*Q}
  have mF : F ∈ V := V.add_mem (V.add_mem (V.add_mem (V.add_mem (V.add_mem (V.add_mem hA
    (cMem _ hx)) (cMem _ hq)) (cMem _ ht)) (cMem _ hH)) (cMem _ hT)) (cMem _ hB)
  have mG : G ∈ V := V.add_mem (V.add_mem (V.add_mem (V.add_mem (V.add_mem hB
    (cMem _ hx)) (cMem _ hq)) (cMem _ ht)) (cMem _ hH)) (cMem _ hT)
  have mZ : Z ∈ V₇ := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have s {p : ℝ[X]} (hp : p ∈ V) : p ∈ V₇ := Submodule.mem_sup_left hp
  have mP : P ∈ V₇ := V₇.add_mem (V₇.add_mem (V₇.add_mem (V₇.add_mem (V₇.add_mem
    (V₇.add_mem (V₇.add_mem mZ (cMem _ (s hx))) (cMem _ (s hq))) (cMem _ (s ht)))
    (cMem _ (s hH))) (cMem _ (s hT))) (cMem _ (s hB))) (cMem _ (s hA))
  have mQ : Q ∈ V₇ := s (V.add_mem (V.add_mem (V.add_mem (V.add_mem hT
    (cMem _ hx)) (cMem _ hq)) (cMem _ ht)) (cMem _ hH))
  have mW : P*Q ∈ V₈ := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have dH : H.natDegree = 8 := degH z
  have dT : T.natDegree = 12 := degT z
  have dA : A.natDegree = 24 := (degAB z).1
  have dB : B.natDegree = 20 := (degAB z).2
  have dF : F.natDegree = 24 := plusC _ (plusC _ (plusC _ (plusC _ (plusC _ (plusC _ dA
    (by simp)) (by simp)) (by simp)) (by rw [dH];decide)) (by rw [dT];decide)) (by rw [dB];decide)
  have dG : G.natDegree = 20 := plusC _ (plusC _ (plusC _ (plusC _ (plusC _ dB
    (by simp)) (by simp)) (by simp)) (by rw [dH];decide)) (by rw [dT];decide)
  have dZ : Z.natDegree = 44 := times dF dG (by decide) (by decide)
  have dP : P.natDegree = 44 := plusC _ (plusC _ (plusC _ (plusC _ (plusC _ (plusC _ (plusC _ dZ
    (by simp)) (by simp)) (by simp)) (by rw [dH];decide)) (by rw [dT];decide))
    (by rw [dB];decide)) (by rw [dA];decide)
  have dQ : Q.natDegree = 12 := plusC _ (plusC _ (plusC _ (plusC _ dT
    (by simp)) (by simp)) (by simp)) (by rw [dH];decide)
  have dW : (P*Q).natDegree = 56 := times dP dQ (by decide) (by decide)
  have lift {p : ℝ[X]} (hp : p ∈ V) : p ∈ V₈ := Submodule.mem_sup_left (s hp)
  have c : C (z 54) ∈ V₈ := by simpa using cMem (z 54) (lift h1)
  have result : cubic8Poly z ∈ V₈ :=
    V₈.add_mem (V₈.add_mem (V₈.add_mem (V₈.add_mem (V₈.add_mem (V₈.add_mem (V₈.add_mem
      (V₈.add_mem (V₈.add_mem mW (cMem _ (lift hx))) (cMem _ (lift hq))) (cMem _ (lift ht)))
      (cMem _ (lift hH))) (cMem _ (lift hT))) (cMem _ (lift hB))) (cMem _ (lift hA)))
      (cMem _ (Submodule.mem_sup_left mZ))) c
  exact w [(24,20,44),(44,12,56)] _ (Word.step h6 (by decide) mF mG dF dG mZ dZ fun h7 =>
    Word.step h7 (by decide) mP mQ dP dQ mW dW fun _ => Word.Trace.finish result)

#print axioms chart_trace
end
end Ch6Upper.Plane56.Intervals.Chart39
