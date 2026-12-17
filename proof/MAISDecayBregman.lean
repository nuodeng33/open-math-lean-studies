module

public import MAISDecayNormal

@[expose] public section

/-! Uniform quantitative strict convexity of the finite softmax loss,
modulo shifts. The proof uses exp(x/2) ≥ 1 + x/2, not a Hessian oracle. -/
namespace MAIS.Decay
noncomputable section
open Filter Topology Set
variable {G : Type*} [Fintype G] [Nonempty G]

def rowMass (u : G → ℝ) := ∑ c, Real.exp (u c)

def shifted (u v : G → ℝ) (c : G) :=
  v c-u c-(Real.log (rowMass v)-Real.log (rowMass u))

def rowGap (u v : G → ℝ) (a : G) :=
  crossEntropy v a - crossEntropy u a - rowDelta u (v-u) a

theorem rowMass_pos (u : G → ℝ) : 0 < rowMass u :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

omit [Nonempty G] in
theorem shifted_self (u : G → ℝ) : shifted u u = 0 := by ext; simp [shifted]

theorem continuous_shifted (u : G → ℝ) : Continuous (shifted u) := by
  have hr : Continuous (fun v : G → ℝ => Real.log (rowMass v)) :=
    (by unfold rowMass; fun_prop : Continuous (@rowMass G _)).log
      (fun v => (rowMass_pos v).ne')
  exact continuous_pi fun c => ((continuous_apply c).sub continuous_const).sub
    (hr.sub continuous_const)

theorem rowGap_identity (u v : G → ℝ) (a : G) :
    rowMass u * rowGap u v a =
      ∑ c, Real.exp (u c) * (Real.exp (shifted u v c) - 1 - shifted u v c) := by
  let d := Real.log (rowMass v)-Real.log (rowMass u)
  have he : (∑ c, Real.exp (u c) * Real.exp (shifted u v c)) = rowMass u := by
    have hh (c : G) : Real.exp (u c) * Real.exp (shifted u v c) =
        Real.exp (v c) / rowMass v * rowMass u := by
      rw [← Real.exp_add,show u c + shifted u v c =
        v c - Real.log (rowMass v) + Real.log (rowMass u) by unfold shifted; ring,
        Real.exp_add,Real.exp_sub,Real.exp_log (rowMass_pos v),Real.exp_log (rowMass_pos u)]
    simp only [hh,← Finset.sum_mul,← Finset.sum_div]
    change rowMass v / rowMass v * rowMass u = _
    rw [div_self (rowMass_pos v).ne',one_mul]
  have hs : (∑ c, Real.exp (u c) * shifted u v c) =
      (∑ c, Real.exp (u c) * (v-u) c) - rowMass u * d := by
    change (∑ c, Real.exp (u c) * (v c-u c-d)) = _
    simp only [Pi.sub_apply, mul_sub _ _ d,Finset.sum_sub_distrib,← Finset.sum_mul,rowMass]
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,he,hs]
  change rowMass u * (Real.log (rowMass v)-v a - (Real.log (rowMass u)-u a) -
    ((∑ c, Real.exp (u c)*(v-u) c) / rowMass u - (v-u) a)) =
    rowMass u - rowMass u - _
  unfold d
  rw [show (v-u) a = v a - u a from rfl]
  field_simp [(rowMass_pos u).ne']
  ring

theorem rowGap_nonneg (u v : G → ℝ) (a : G) : 0 ≤ rowGap u v a := by
  apply nonneg_of_mul_nonneg_right _ (rowMass_pos u)
  rw [rowGap_identity]
  exact Finset.sum_nonneg fun c _ => mul_nonneg (Real.exp_pos _).le
    (by linarith only [Real.add_one_le_exp (shifted u v c)])

theorem rowGap_upper (u v : G → ℝ) (a : G) :
    crossEntropy v a - crossEntropy u a ≤ rowDelta v (v-u) a := by
  have h := rowGap_nonneg v u a
  have hh : rowDelta v (u-v) a = -rowDelta v (v-u) a := by
    rw [← neg_sub v u]
    simp only [rowDelta,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,neg_div]
    ring
  unfold rowGap at h
  linarith

theorem rowGap_lower (u v : G → ℝ) (a c : G) (hh : -1 ≤ shifted u v c) :
    Real.exp (u c) * (shifted u v c)^2 ≤ 4 * rowMass u * rowGap u v a := by
  have hl : (shifted u v c)^2 ≤ 4*(Real.exp (shifted u v c)-1-shifted u v c) := by
    set x := shifted u v c
    have hp := pow_le_pow_left₀ (show 0 ≤ x/2+1 by linarith) (Real.add_one_le_exp (x/2)) 2
    rw [sq (Real.exp _),← Real.exp_add,show x/2+x/2=x by ring] at hp
    linarith only [hp]
  rw [mul_assoc, rowGap_identity]
  apply (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (fun i _ => mul_nonneg (Real.exp_pos _).le
      (show 0 ≤ Real.exp (shifted u v i)-1-shifted u v i by
        linarith only [Real.add_one_le_exp (shifted u v i)]))
    (Finset.mem_univ c)) (by norm_num)

#print axioms rowGap_upper
#print axioms rowGap_lower
end
end MAIS.Decay
