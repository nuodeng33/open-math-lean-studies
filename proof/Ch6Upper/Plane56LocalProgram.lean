module
public import Ch6Upper.Plane56Motion
public import Ch6Upper.Plane56HeadRows

@[expose] public section

/-! The local right inverse is a family of eight-product programs in the
    original 55 coefficient coordinates. -/
namespace Ch6Upper.Plane56
open Set Filter Topology Polynomial MultiplicationBudget JetWords.LowPlane Ch6Upper.BoxInverse
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

def params (ψ : TargetSpace → TargetSpace) (R δ : ℝ) (g : TargetSpace → ℝ)
    (y : TargetSpace) : ProgramParams :=
  let s := R*δ*g y
  let a := divide y s
  let z := ψ (target (rescale R δ (y,g y)))
  (lows z a,a 5,a 4,s)

def Realized (q : ProgramParams) (y : TargetSpace) : Prop :=
  q.2.2.2 ≠ 0 ∧ 0 < q.1 31 ∧ 1 < q.1 32 - q.1 40 ∧ 0 < 2*q.1 2 + q.1 0 ∧
  finalImage q = y ∧ Computes (inputs ℝ) 8 (rowsPoly y)

private theorem rescale_eq (y : TargetSpace) (R δ v : ℝ) :
    higher (rowsPoly (divide y (R*δ*v))) = rescale R δ (y,v) := by
  funext i
  have h := low_rows (divide y (R*δ*v)) ⟨54-i.val,by omega⟩
  change _ = y ⟨54-i.val,by omega⟩ / (R*δ*v)^(56-(54-i.val)) at h
  rw [show 56 - (54-i.val) = weight i by unfold weight; omega] at h
  exact h

private lemma undo {a b c t u δ v : ℝ} (R : ℝ) (sgn : δ = 1 ∨ δ = -1)
    (h : v^53 + t*b*v + δ*a*u*v^2 - δ*c = 0) :
    (R*δ*v)^53+t*(R^52*b)*(R*δ*v)+u*(R^51*a)*(R*δ*v)^2=R^53*c := by
  rcases sgn with e|e
  · subst δ
    linear_combination R^53 * h
  · subst δ
    linear_combination -R^53 * h

private lemma constraint (y : TargetSpace) (R δ v t u : ℝ) (hR : R ≠ 0)
    (hs : R*δ*v ≠ 0) (sgn : δ = 1 ∨ δ = -1)
    (e : v^53+t*(y 4/R^52)*v+δ*(y 5/R^51)*u*v^2-δ*(y 3/R^53) = 0) :
    divide y (R*δ*v) 3 = 1 + t * divide y (R*δ*v) 4 + u * divide y (R*δ*v) 5 := by
  have h := undo R sgn (a:=y 5/R^51) (b:=y 4/R^52) (c:=y 3/R^53) (t:=t) (u:=u) (v:=v) e
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hR),mul_div_cancel₀ _ (pow_ne_zero _ hR),
    mul_div_cancel₀ _ (pow_ne_zero _ hR)] at h
  generalize hw : R*δ*v = w at h hs ⊢
  change y 3/w^53 = 1 + t * (y 4/w^52) + u * (y 5/w^51)
  field_simp
  linear_combination -h

theorem realize {ψ : TargetSpace → TargetSpace} {R δ : ℝ} {g : TargetSpace → ℝ}
    {y : TargetSpace} (hs : R * δ * g y ≠ 0) (sgn : δ=1 ∨ δ= -1)
    (hbox : InChart (ψ (target (rescale R δ (y,g y)))))
    (hchart : chart (ψ (target (rescale R δ (y,g y)))) = target (rescale R δ (y,g y)))
    (e : equation (projected ψ 0) (projected ψ 1) R δ (y,g y) = 0) :
    Realized (params ψ R δ g y) y := by
  let s := R*δ*g y
  let z := ψ (target (rescale R δ (y,g y)))
  let a := divide y s
  have k : 0 < z 31 := lt_trans (by norm_num) hbox.positive
  have hk : 0 < lows z a 31 := k
  have hc : a 3 = 1 + z 0*a 4 + z 1*a 5 :=
    constraint y R δ (g y) (z 0) (z 1) (left_ne_zero_of_mul (left_ne_zero_of_mul hs)) hs sgn e
  have hp : chart z = target (higher (rowsPoly a)) := by
    unfold a s
    rw [rescale_eq]
    exact hchart
  have hm : (rowsPoly a).coeff 3 = 1 + z 0*(rowsPoly a).coeff 4 + z 1*(rowsPoly a).coeff 5 := by
    rw [show (rowsPoly a).coeff 3 = a 3 from low_rows a 3,
      show (rowsPoly a).coeff 4 = a 4 from low_rows a 4,
      show (rowsPoly a).coeff 5 = a 5 from low_rows a 5]
    exact hc
  have ha : adjusted (lows z a) (a 5) (a 4) = rowsPoly a := by
    have h := solve_readout (head_rows a) hp hm
    rw [show (rowsPoly a).coeff 5 = a 5 from low_rows a 5,
      show (rowsPoly a).coeff 4 = a 4 from low_rows a 4,← lows_eq] at h
    exact h
  exact ⟨hs,hk,hbox.separation,hbox.pivot,final_exact hs (x:=y) ha,row_program hs hk (x:=y) ha⟩

#print axioms realize
end
end Ch6Upper.Plane56
