module
public import Ch6Upper.Plane56Trace
public import Ch6Upper.Plane56Degrees

@[expose] public section

/-! A gate-by-gate realization of history 56. Each degree assertion refers to
    the input factors or to a readout of the available space after the gate. -/
namespace Ch6Upper.Plane56.Word
open Polynomial MultiplicationBudget Ch6Upper.BoxInverse Ch6Upper.Eight55
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

private lemma rLinAux_mem_space (V : Space ℝ) :
    ∀ (acc : ℝ[X]) (cs : List ℝ) (bs : List ℝ[X]),
      acc ∈ V → (∀ P ∈ bs, P ∈ V) → rLinAux acc cs bs ∈ V
  | _acc, [], _, hacc, _ => hacc
  | _acc, _ :: _, [], hacc, _ => hacc
  | acc, c :: cs, b :: bs, hacc, hbs =>
    rLinAux_mem_space V (acc + C c * b) cs bs
      (V.add_mem hacc (by rw [← Polynomial.smul_eq_C_mul]; exact V.smul_mem c (hbs b (List.mem_cons_self ..))))
      (fun P hP => hbs P (List.mem_cons_of_mem _ hP))

private lemma rLin_mem_space (V : Space ℝ) (cs : List ℝ) (bs : List ℝ[X])
    (hbs : ∀ P ∈ bs, P ∈ V) : rLin cs bs ∈ V :=
  rLinAux_mem_space V 0 cs bs V.zero_mem hbs

private lemma c_mul_mem (V : Space ℝ) (c : ℝ) {p : ℝ[X]} (hp : p ∈ V) : C c * p ∈ V := by
  rw [← Polynomial.smul_eq_C_mul]; exact V.smul_mem c hp

theorem history (z : VecN 55) (hk : 0 < z 31) (α β : ℝ) :
    Trace (inputs ℝ) gates (adjusted z α β) := by
  have hd : 0 ≤ Hdisc (z 0) (z 1) (-(z 0)) (eighth (z 0) (z 1) (z 2)) := by
    rw [disc]
    exact sq_nonneg _
  obtain ⟨u, v, b, d, c, e, hHfac⟩ :=
    (H_real_factorization_iff (z 0) (z 1) (-(z 0)) (eighth (z 0) (z 1) (z 2))
      (z 3) (z 4) (z 5)).mpr hd
  set t := z 0; set a := z 1
  set S : ℝ[X] := X ^ 2
  set Q0 : ℝ[X] := Q z
  set R0 : ℝ[X] := L z
  set H0 : ℝ[X] := H z
  set F1 : ℝ[X] := R0 + C u * Q0 + C b * S + C c * X
  set F2 : ℝ[X] := R0 + C v * Q0 + C d * S + C e * X
  set P0 : ℝ[X] := F1 * F2
  set T0 : ℝ[X] := T z
  set A0 : ℝ[X] := M z
  set F0 : ℝ[X] := N z
  set G0 : ℝ[X] := K z
  set L0 : ℝ[X] := R z
  set V0 : Space ℝ := inputs ℝ
  have h1_0 : (1 : ℝ[X]) ∈ V0 := Submodule.subset_span (by simp)
  have hX_0 : (X : ℝ[X]) ∈ V0 := Submodule.subset_span (by simp)
  set V1 : Space ℝ := V0 ⊔ Submodule.span ℝ {S}
  have h1_1 : (1 : ℝ[X]) ∈ V1 := Submodule.mem_sup_left h1_0
  have hX_1 : (X : ℝ[X]) ∈ V1 := Submodule.mem_sup_left hX_0
  have hS_1 : S ∈ V1 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hQ_eq : Q0 = S * (S + C t * X) := by
    change Qpoly t = X ^ 2 * (X ^ 2 + C t * X)
    unfold Qpoly; ring
  have hQ_rhs_1 : S + C t * X ∈ V1 :=
    V1.add_mem hS_1 (c_mul_mem V1 t hX_1)
  set V2 : Space ℝ := V1 ⊔ Submodule.span ℝ {Q0}
  have h1_2 : (1 : ℝ[X]) ∈ V2 := Submodule.mem_sup_left h1_1
  have hX_2 : (X : ℝ[X]) ∈ V2 := Submodule.mem_sup_left hX_1
  have hS_2 : S ∈ V2 := Submodule.mem_sup_left hS_1
  have hQ_2 : Q0 ∈ V2 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  set Rraw : ℝ[X] := (Q0 + C (a + t ^ 2) * S) * X
  have hR_lhs_2 : Q0 + C (a + t ^ 2) * S ∈ V2 :=
    V2.add_mem hQ_2 (c_mul_mem V2 (a + t ^ 2) hS_2)
  set V3 : Space ℝ := V2 ⊔ Submodule.span ℝ {Rraw}
  have h1_3 : (1 : ℝ[X]) ∈ V3 := Submodule.mem_sup_left h1_2
  have hX_3 : (X : ℝ[X]) ∈ V3 := Submodule.mem_sup_left hX_2
  have hS_3 : S ∈ V3 := Submodule.mem_sup_left hS_2
  have hQ_3 : Q0 ∈ V3 := Submodule.mem_sup_left hQ_2
  have hRraw_3 : Rraw ∈ V3 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hR_eq : R0 = Rraw - C t * Q0 := by
    change Rpoly a = (Qpoly t + C (a + t ^ 2) * X ^ 2) * X - C t * Qpoly t
    unfold Rpoly Qpoly; simp only [map_add, map_pow]; ring
  have hR_3 : R0 ∈ V3 := by
    rw [hR_eq]; exact V3.sub_mem hRraw_3 (c_mul_mem V3 t hQ_3)
  have hF1_3 : F1 ∈ V3 :=
    V3.add_mem (V3.add_mem (V3.add_mem hR_3 (c_mul_mem V3 u hQ_3)) (c_mul_mem V3 b hS_3))
      (c_mul_mem V3 c hX_3)
  have hF2_3 : F2 ∈ V3 :=
    V3.add_mem (V3.add_mem (V3.add_mem hR_3 (c_mul_mem V3 v hQ_3)) (c_mul_mem V3 d hS_3))
      (c_mul_mem V3 e hX_3)
  set V4 : Space ℝ := V3 ⊔ Submodule.span ℝ {P0}
  have h1_4 : (1 : ℝ[X]) ∈ V4 := Submodule.mem_sup_left h1_3
  have hX_4 : (X : ℝ[X]) ∈ V4 := Submodule.mem_sup_left hX_3
  have hS_4 : S ∈ V4 := Submodule.mem_sup_left hS_3
  have hQ_4 : Q0 ∈ V4 := Submodule.mem_sup_left hQ_3
  have hR_4 : R0 ∈ V4 := Submodule.mem_sup_left hR_3
  have hP0_4 : P0 ∈ V4 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hH_4 : H0 ∈ V4 := by
    have hH_eq : H0 = P0 - C (P0.coeff 5) * R0 - C (P0.coeff 4) * Q0 -
        C (P0.coeff 2) * S - C (P0.coeff 1) * X := by
      have := hHfac.symm
      unfold reduceOldH at this
      exact this
    rw [hH_eq]
    exact V4.sub_mem (V4.sub_mem (V4.sub_mem (V4.sub_mem hP0_4
      (c_mul_mem V4 _ hR_4)) (c_mul_mem V4 _ hQ_4)) (c_mul_mem V4 _ hS_4)) (c_mul_mem V4 _ hX_4)
  have hW_4 : ∀ p ∈ U z, p ∈ V4 := by
    intro p hp; unfold U at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hI_4 : I z ∈ V4 := V4.add_mem hH_4 (rLin_mem_space V4 _ _ hW_4)
  have hJ_4 : J z ∈ V4 := by
    refine V4.add_mem hQ_4 (rLin_mem_space V4 _ _ ?_)
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> assumption
  set V5 : Space ℝ := V4 ⊔ Submodule.span ℝ {T0}
  have h1_5 : (1 : ℝ[X]) ∈ V5 := Submodule.mem_sup_left h1_4
  have hX_5 : (X : ℝ[X]) ∈ V5 := Submodule.mem_sup_left hX_4
  have hS_5 : S ∈ V5 := Submodule.mem_sup_left hS_4
  have hQ_5 : Q0 ∈ V5 := Submodule.mem_sup_left hQ_4
  have hR_5 : R0 ∈ V5 := Submodule.mem_sup_left hR_4
  have hH_5 : H0 ∈ V5 := Submodule.mem_sup_left hH_4
  have hT_5 : T0 ∈ V5 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hV_5 : ∀ p ∈ V z, p ∈ V5 := by
    intro p hp; unfold V U at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hW_5 : ∀ p ∈ U z, p ∈ V5 := by
    intro p hp; unfold U at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hA_5 : A0 ∈ V5 := V5.add_mem hT_5 (rLin_mem_space V5 _ _ hV_5)
  have hF_5 : F0 ∈ V5 := rLin_mem_space V5 _ _ hV_5
  have hG_5 : G0 ∈ V5 := rLin_mem_space V5 _ _ hV_5
  have hL_5 : L0 ∈ V5 := V5.add_mem hH_5 (rLin_mem_space V5 _ _ hW_5)
  let l := Real.sqrt (z 31)
  have hl : l^2 = z 31 := Real.sq_sqrt hk.le
  have hl0 : l ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have leq := equalHead_forward A0 L0 F0 G0 (z 31) l hl hl0
  let U1 := (A0 + C l * L0 - F0 - C l * G0) * (A0 + C l * L0 + F0 + C l * G0)
  let U2 := (A0 - C l * L0 - F0 + C l * G0) * (A0 - C l * L0 + F0 - C l * G0)
  have lR := c_mul_mem V5 l hL_5
  have lK := c_mul_mem V5 l hG_5
  have hU1_lhs := V5.sub_mem (V5.sub_mem (V5.add_mem hA_5 lR) hF_5) lK
  have hU1_rhs := V5.add_mem (V5.add_mem (V5.add_mem hA_5 lR) hF_5) lK
  set V6 : Space ℝ := V5 ⊔ Submodule.span ℝ {U1}
  have hU2_lhs : A0 - C l * L0 - F0 + C l * G0 ∈ V6 :=
    Submodule.mem_sup_left (V5.add_mem (V5.sub_mem (V5.sub_mem hA_5 lR) hF_5) lK)
  have hU2_rhs : A0 - C l * L0 + F0 - C l * G0 ∈ V6 :=
    Submodule.mem_sup_left (V5.sub_mem (V5.add_mem (V5.sub_mem hA_5 lR) hF_5) lK)
  set V7 : Space ℝ := V6 ⊔ Submodule.span ℝ {U2}
  have h1_7 : (1 : ℝ[X]) ∈ V7 := Submodule.mem_sup_left (Submodule.mem_sup_left h1_5)
  have hX_7 : (X : ℝ[X]) ∈ V7 := Submodule.mem_sup_left (Submodule.mem_sup_left hX_5)
  have hS_7 : S ∈ V7 := Submodule.mem_sup_left (Submodule.mem_sup_left hS_5)
  have hQ_7 : Q0 ∈ V7 := Submodule.mem_sup_left (Submodule.mem_sup_left hQ_5)
  have hR_7 : R0 ∈ V7 := Submodule.mem_sup_left (Submodule.mem_sup_left hR_5)
  have hH_7 : H0 ∈ V7 := Submodule.mem_sup_left (Submodule.mem_sup_left hH_5)
  have hT_7 : T0 ∈ V7 := Submodule.mem_sup_left (Submodule.mem_sup_left hT_5)
  have hU1_7 : U1 ∈ V7 := Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hU2_7 : U2 ∈ V7 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have ha7 : A z ∈ V7 := by
    have eq : C (1 / 2 : ℝ) * (U1 + U2) = A z := leq.1
    rw [← eq]
    exact c_mul_mem V7 _ (V7.add_mem hU1_7 hU2_7)
  have hb7 : B z ∈ V7 := by
    have eq : C (1 / (4*l)) * (U1 - U2) = B z := leq.2
    rw [← eq]
    exact c_mul_mem V7 _ (V7.sub_mem hU1_7 hU2_7)
  have hw7 : ∀ p ∈ W z, p ∈ V7 := by
    intro p hp
    simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hwp7 : ∀ p ∈ Wp z, p ∈ V7 := by
    intro p hp
    simp only [Wp, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hf : F z ∈ V7 := V7.add_mem ha7 (rLin_mem_space V7 _ _ hw7)
  have hg : G z ∈ V7 := V7.add_mem ha7 (rLin_mem_space V7 _ _ hwp7)
  set V8 : Space ℝ := V7 ⊔ Submodule.span ℝ {F z * G z}
  have hp : F z * G z ∈ V8 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have ho : output z ∈ V8 := V8.add_mem hp (Submodule.mem_sup_left (rLin_mem_space V7 _ _ hw7))
  have result : adjusted z α β ∈ V8 := V8.add_mem
    (V8.add_mem ho (Submodule.mem_sup_left (c_mul_mem V7 α hR_7)))
    (Submodule.mem_sup_left (c_mul_mem V7 β hQ_7))
  have hS_eq : X * X = S := by simp [S,sq]
  have ds : S.natDegree = 2 := natDegree_X_pow 2
  obtain ⟨a₁,a₂,a₃,a₄⟩ := four_factors z l
  have hU1_6 : U1 ∈ V6 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have d₆ : U1.natDegree = 28 := mul_exact a₁ a₂ (by decide) (by decide)
  have d₈ : (F z * G z).natDegree = 56 := mul_exact (dF z) (dG z) (by decide) (by decide)
  unfold gates
  refine step initial (by decide) hX_0 hX_0 natDegree_X natDegree_X (r:=S) ?_ ds ?_
  · rw [hS_eq]; exact hS_1
  rw [hS_eq]
  intro cov₁
  refine step cov₁ (by decide) hS_1 hQ_rhs_1 ds (dquad t) (r:=Q0) ?_ (dQ z) ?_
  · rw [← hQ_eq]; exact hQ_2
  rw [← hQ_eq]
  intro cov₂
  refine step cov₂ (by decide) hR_lhs_2 hX_2 (dquart z _) natDegree_X hR_3 (dL z) ?_
  intro cov₃
  refine step cov₃ (by decide) hF1_3 hF2_3 (dfifth z u b c) (dfifth z v d e)
    hH_4 (dH z) ?_
  intro cov₄
  refine step cov₄ (by decide) hI_4 hJ_4 (dI z) (dJ z) hT_5 (dT z) ?_
  intro cov₅
  refine step cov₅ (by decide) hU1_lhs hU1_rhs a₁ a₂ hU1_6 d₆ ?_
  intro cov₆
  refine step cov₆ (by decide) hU2_lhs hU2_rhs a₃ a₄ hb7 (dB z) ?_
  intro cov₇
  exact step cov₇ (by decide) hf hg (dF z) (dG z) hp d₈ (fun _ => .finish result)

#print axioms history
end
end Ch6Upper.Plane56.Word
