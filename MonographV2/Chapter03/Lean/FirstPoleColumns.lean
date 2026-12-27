import FirstPoleTail

/-! Projection away from the octic. The two free columns of the low
correction do not contribute in degrees 3,5,6 or 8. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 18000

variable {K : Type} [Field K]

def cut (V : K[X]) (i : ℕ) (Z : K[X]) := Z.coeff i-Z.coeff 8*V.coeff i

theorem cut_add (V : K[X]) (i : ℕ) (A B : K[X]) :
    cut V i (A+B)=cut V i A+cut V i B := by
  simp only [cut,coeff_add]
  ring

theorem cut_sub (V : K[X]) (i : ℕ) (A B : K[X]) :
    cut V i (A-B)=cut V i A-cut V i B := by
  simp only [cut,coeff_sub]
  ring

theorem cut_scale (V : K[X]) (i : ℕ) (a : K) (A : K[X]) :
    cut V i (C a*A)=a*cut V i A := by
  simp only [cut,coeff_C_mul]
  ring

theorem cut_below (V : K[X]) (i : ℕ) (hi : 4 < i ∨ i = 3)
    {A : K[X]} (h : lowSpace A) : cut V i A=0 := by
  rw [cut,coeff_eq_zero_above h.1 (by decide : 4<8),zero_mul,sub_zero]
  rcases hi with u|rfl
  · exact coeff_eq_zero_above h.1 u
  · exact h.2

theorem cut_axis (V : K[X]) (i : ℕ) (hi : 4 < i ∨ i = 3) (h : K) :
    cut V i (axis h)=0 := by
  apply cut_below V i hi
  constructor
  · unfold axis
    compute_degree!
  · simp [axis,coeff_X_pow]

theorem cut_correction {V W : K[X]} (hv : Centered V 8) (x u : K)
    (i : ℕ) (hi : 4 < i ∨ i = 3) : cut V i (cFactor V W x u)=0 := by
  rw [cFactor,cut_sub,cut_below V i hi ⟨lowCorr_bound _ _ _ _,lowCorr_prev _ _ _ _⟩,
    cut,hv.top,one_mul,sub_self,sub_zero]

theorem cut_original [CharZero K] (z : AffineB.Labels K) (i : ℕ) (hi : 4 < i ∨ i = 3) :
    cut (secV (AffineB.F z) (origInput z)) i (AffineB.F z%ₘAffineB.twelfth z)=0 := by
  rw [orig_rem,cut_add,cut_below _ _ hi (orig_res_low z),cut_scale,
    ←(original_factors z).1]
  have hv := v_top (AffineB.F_top z) (section_center (AffineB.F z) (origInput z))
  rw [secC,secV,cut_correction hv _ _ i hi,mul_zero,add_zero]

theorem cut_square_aux (T V W L P : K[X]) (t d r h : K)
    (hT : T=L+V*W) (hw : Centered W 4) (hk : 2*h=W.coeff 2) :
    squarePart T V W P t d r h =
      C (h^2-W.coeff 0)*V-C (W.coeff 1)*(X*V)-L+C (P.coeff 11)*X^3 -
      C (2*t)*(axis h*axis h) - C t*W - offset d r + C (h*P.coeff 11)*X := by
  have hH : axis h*axis h=W+C (h^2-W.coeff 0)-C (W.coeff 1)*X := by
    conv_rhs =>
      lhs
      lhs
      rw [w_expand hw]
    rw [←hk]
    simp only [axis,map_sub,map_pow,map_mul,map_ofNat]
    ring
  dsimp only [squarePart]
  rw [hT]
  have m : axis h*(C (P.coeff 11)*X)=C (P.coeff 11)*X^3+C (h*P.coeff 11)*X := by
    rw [axis,map_mul]
    ring
  rw [m]
  linear_combination V*hH

theorem cut_square (T V W L P : K[X]) (t d r h : K)
    (hT : T=L+V*W) (hv : Centered V 8) (hw : Centered W 4)
    (hL : L.natDegree≤6) (hk : 2*h=W.coeff 2)
    (i : ℕ) (hi : 4 < i ∨ i = 3) :
    cut V i (squarePart T V W P t d r h) =
      (if i=3 then P.coeff 11 else 0)-L.coeff i-W.coeff 1*V.coeff (i-1) := by
  have hH : lowSpace (axis h*axis h) := by
    constructor
    · unfold axis
      compute_degree!
    · simp only [axis,add_mul,mul_add,coeff_add,coeff_X_pow_mul',coeff_C_mul,coeff_X_pow,coeff_C]
      norm_num
  have hb : lowSpace (offset d r) := by
    constructor
    · unfold offset
      compute_degree!
    · simp [offset]
  have hz : cut V i (C (h*P.coeff 11)*X) = 0 := by
    apply cut_below V i hi
    constructor
    · compute_degree!
    · simp
  have ht : lowSpace W := ⟨hw.degree.le,hw.prev (by decide)⟩
  have ha : cut V i (X*V)=V.coeff (i-1) := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
    have he : (X*V).coeff 8=0 := by
      change (X*V).coeff (7+1)=0
      rw [coeff_X_mul]
      exact hv.prev (by decide)
    rw [hj,cut,he,zero_mul,sub_zero,coeff_X_mul,Nat.succ_sub_one]
  have ht3 : cut V i (X^3) = if i=3 then 1 else 0 := by
    simp only [cut,coeff_X_pow,ite_eq_right (by decide : (8:ℕ)≠3),zero_mul,sub_zero]
  rw [cut_square_aux _ _ _ _ _ _ _ _ _ hT hw hk,cut_add,cut_sub,cut_sub,cut_sub,
    cut_add,cut_sub,cut_sub,hz,cut_scale,cut_scale,cut_scale,cut_scale,cut_scale,
    cut_below V i hi hH,cut_below V i hi ht,cut_below V i hi hb,ha,ht3]
  rw [cut,cut,hv.top,coeff_eq_zero_above hL (by decide : 6 < 8)]
  split <;> ring

#print axioms cut_original
#print axioms cut_square
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
