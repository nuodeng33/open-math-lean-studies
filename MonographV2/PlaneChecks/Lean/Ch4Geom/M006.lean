module
public import Ch4Geom.M005

-- Source DropUnion.BCenteredPrefixSpan
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set
noncomputable section
set_option maxHeartbeats 1000000

def bShiftLin (t : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun P := P.comp (X+C t)
  map_add' P Q := add_comp
  map_smul' c P := by simp only [smul_eq_C_mul,mul_comp,C_comp,RingHom.id_apply]

lemma bShiftLin_apply (t : ℝ) (P : ℝ[X]) : bShiftLin t P=P.comp (X+C t) := rfl

lemma prefix_const_mem (W : Submodule ℝ ℝ[X]) (h : (1:ℝ[X])∈W) (c : ℝ) : C c∈W := by
  rw [←mul_one (C c),←smul_eq_C_mul]
  exact Submodule.smul_mem W _ h

local macro "submem" : tactic => `(tactic| repeat' first | assumption | apply Submodule.add_mem | apply Submodule.sub_mem | apply Submodule.smul_mem)

/-- Exact original centered prefix-space transport, including all D0=0 and nongeneric finite parameters. -/
theorem bCenter_prefix_span (u : Fin 25→ℝ) :
    Submodule.map (bShiftLin (bCenter u)) (normPrefixSpan .product20 u 6)=V_sub (bCenteredPrefix u) := by
  let p := bCenteredPrefix u
  let t := bCenter u
  let W := Submodule.map (bShiftLin t) (normPrefixSpan .product20 u 6)
  have hv (j : Fin 6) : vBasis p j∈V_sub p := Submodule.subset_span ⟨j,rfl⟩
  have h0 : (1:ℝ[X])∈V_sub p := hv 0
  have h1 : (X:ℝ[X])∈V_sub p := hv 1
  have h2 : S_poly∈V_sub p := hv 2
  have h3 : Q_poly∈V_sub p := hv 3
  have h4 : H_drop p∈V_sub p := hv 4
  have h5 : T_drop p∈V_sub p := hv 5
  have hc (a : ℝ) : C a∈V_sub p := prefix_const_mem _ h0 a
  have hw (j : Fin 8) (hj : j.val < 6) : (nb u j).comp (X+C t)∈W := by
    exact ⟨nb u j,bPrefix_basis_mem u 6 j hj,rfl⟩
  change W=V_sub p
  apply le_antisymm
  · dsimp [W]
    rw [normPrefixSpan,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨j,hj,rfl⟩,rfl⟩
    change (nb u j).comp (X+C t) ∈ V_sub p
    fin_cases j
    · change (1:ℝ[X]).comp (X+C t)∈V_sub p
      rw [one_comp]; exact h0
    · change (X:ℝ[X]).comp (X+C t)∈V_sub p
      rw [X_comp]
      exact Submodule.add_mem _ h1 (hc t)
    · change (X*X:ℝ[X]).comp (X+C t)∈V_sub p
      rw [mul_comp,X_comp]
      have he : (X+C t)*(X+C t)=S_poly+C (2*t)*X+C (t^2) := by simp only [S_poly,map_mul,map_pow,map_ofNat]; ring
      rw [he,←smul_eq_C_mul]; exact Submodule.add_mem _ (Submodule.add_mem _ h2 (Submodule.smul_mem _ _ h1)) (hc _)
    · change (nb u 3).comp (X+C (bCenter u))∈V_sub p
      rw [bCenter_quartic,←smul_eq_C_mul,←smul_eq_C_mul]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ h3 (Submodule.smul_mem _ _ h2)) (Submodule.smul_mem _ _ h1)) (hc _)
    · change (nb u 4).comp (X+C (bCenter u))∈V_sub p
      rw [bCenter_octic,←smul_eq_C_mul,←smul_eq_C_mul,←smul_eq_C_mul]
      submem
      exact hc _
    · change (nb u 5).comp (X+C (bCenter u))∈V_sub p
      rw [bCenter_dodecic,←smul_eq_C_mul,←smul_eq_C_mul,←smul_eq_C_mul,←smul_eq_C_mul]
      submem
      exact hc _
    · norm_num at hj
    · norm_num at hj
  · have w0 : (1:ℝ[X])∈W := by
      have h := hw 0 (by decide)
      change (1:ℝ[X]).comp (X+C t)∈W at h
      rwa [one_comp] at h
    have wc (a : ℝ) : C a∈W := prefix_const_mem _ w0 a
    have w1 : (X:ℝ[X])∈W := by
      have h := hw 1 (by decide)
      change (X:ℝ[X]).comp (X+C t)∈W at h
      rw [X_comp] at h
      have he : X=(X+C t)-C t := by ring
      rw [he]; exact Submodule.sub_mem _ h (wc t)
    have w2 : S_poly∈W := by
      have h := hw 2 (by decide)
      change (X*X:ℝ[X]).comp (X+C t)∈W at h
      rw [mul_comp,X_comp] at h
      have he : S_poly=(X+C t)*(X+C t)-C (2*t)*X-C (t^2) := by simp only [S_poly,map_mul,map_pow,map_ofNat]; ring
      rw [he,←smul_eq_C_mul]
      submem
      exact wc _
    have w3 : Q_poly∈W := by
      have h := hw 3 (by decide)
      change (nb u 3).comp (X+C (bCenter u))∈W at h
      rw [bCenter_quartic] at h
      have he : Q_poly=(Q_poly-C (6*t^2)*S_poly-C (8*t^3)*X-C (3*t^4))+C (6*t^2)*S_poly+C (8*t^3)*X+C (3*t^4) := by ring
      rw [he]
      apply Submodule.add_mem _ _ (wc _)
      apply Submodule.add_mem _ _ (by rw [←smul_eq_C_mul]; exact Submodule.smul_mem _ _ w1)
      exact Submodule.add_mem _ h (by rw [←smul_eq_C_mul]; exact Submodule.smul_mem _ _ w2)
    have w4 : H_drop p∈W := by
      have h := hw 4 (by decide)
      change (nb u 4).comp (X+C (bCenter u))∈W at h
      rw [bCenter_octic] at h
      have he : H_drop p=(H_drop p+C (bCenteredH4 u)*Q_poly+C (bCenteredH2 u)*S_poly+C (bCenteredH1 u)*X+C (bCenteredH0 u))-C (bCenteredH4 u)*Q_poly-C (bCenteredH2 u)*S_poly-C (bCenteredH1 u)*X-C (bCenteredH0 u) := by ring
      rw [he]
      apply Submodule.sub_mem _ _ (wc _)
      apply Submodule.sub_mem _ _ (by rw [←smul_eq_C_mul]; exact Submodule.smul_mem _ _ w1)
      apply Submodule.sub_mem _ _ (by rw [←smul_eq_C_mul]; exact Submodule.smul_mem _ _ w2)
      exact Submodule.sub_mem _ h (by rw [←smul_eq_C_mul]; exact Submodule.smul_mem _ _ w3)
    have w5 : T_drop p∈W := by
      have h := hw 5 (by decide)
      change (nb u 5).comp (X+C (bCenter u))∈W at h
      rw [bCenter_dodecic] at h
      have he : T_drop p=(T_drop p+C (bCenterT8 u)*H_drop p+C (bCenterT4 u)*Q_poly+C (bCenterT2 u)*S_poly+C (bCenterT1 u)*X+C (bCenterT0 u))-C (bCenterT8 u)*H_drop p-C (bCenterT4 u)*Q_poly-C (bCenterT2 u)*S_poly-C (bCenterT1 u)*X-C (bCenterT0 u) := by ring
      rw [he]
      apply Submodule.sub_mem _ _ (wc _)
      apply Submodule.sub_mem _ _ (by rw [←smul_eq_C_mul]; exact Submodule.smul_mem _ _ w1)
      apply Submodule.sub_mem _ _ (by rw [←smul_eq_C_mul]; exact Submodule.smul_mem _ _ w2)
      apply Submodule.sub_mem _ _ (by rw [←smul_eq_C_mul]; exact Submodule.smul_mem _ _ w3)
      exact Submodule.sub_mem _ h (by rw [←smul_eq_C_mul]; exact Submodule.smul_mem _ _ w4)
    apply Submodule.span_le.mpr
    rintro P ⟨j,rfl⟩
    fin_cases j <;> first | exact w0 | exact w1 | exact w2 | exact w3 | exact w4 | exact w5

#print axioms bCenter_prefix_span
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1
