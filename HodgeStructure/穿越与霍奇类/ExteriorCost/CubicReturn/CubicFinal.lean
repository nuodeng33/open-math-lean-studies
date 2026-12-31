import CubicGraph
import CubicCosets
import CubicSign

namespace CubicReturn

theorem rootValue : ∃ b : ℝ, 0 < b ∧ b^2+2*b^3 = 1 ∧
    435516852/1000000000 < 1/(1+3*b^2) ∧ 1/(1+3*b^2) < 435516853/1000000000 := by
  let f := fun x : ℝ => x^2 + 2*x^3
  let a : ℝ := 6572981061/10000000000
  let c : ℝ := 6572981062/10000000000
  have hc : Continuous f := (continuous_id.pow 2).add (continuous_const.mul (continuous_id.pow 3))
  have he : (1:ℝ) ∈ Set.Icc (f a) (f c) := by norm_num [Set.mem_Icc, f, a, c]
  obtain ⟨b,hb,hg⟩ := intermediate_value_Icc (by norm_num [a,c] : a ≤ c) hc.continuousOn he
  obtain ⟨hl,hu⟩ := Set.mem_Icc.mp hb
  have h0 : 0 ≤ a := by norm_num [a]
  have hp : 0 < 1+3*b^2 := by positivity
  refine ⟨b,lt_of_lt_of_le (by norm_num [a]) hl,hg,?_,?_⟩
  · rw [lt_div_iff₀ hp]
    have ht := pow_le_pow_left₀ (h0.trans hl) hu 2
    unfold c at ht
    linarith
  · rw [div_lt_iff₀ hp]
    have ht := pow_le_pow_left₀ h0 hl 2
    unfold a at ht
    linarith

theorem rootUnique {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (h1 : b^2+2*b^3=1) (h2 : c^2+2*c^3=1) : b=c := by
  have hp : 0 < b+c+2*(b^2+b*c+c^2) := by positivity
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (b-c)*(b+c+2*(b^2+b*c+c^2))=0 by linarith)).resolve_right hp.ne'

theorem explicitSuccess {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {r : Input I J K} {x : Input I K L} {y : Input J K L}
    (s : Signs I J K L) {v w : ℝ} (hr : Conditions r v w)
    (hx : Conditions x v w) (hy : Conditions y v w) (hv : 0 ≤ v)
    (hgate : 435516853*energy x ≤ 1000000000) :
    0 < network r x y s := by
  obtain ⟨b,hb,lim,_,hbig⟩ := rootValue
  apply recover s hr hx hy hv hb.le lim.le
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 1000000000),div_mul_eq_mul_div,
    div_lt_iff₀ (by positivity : 0 < 1+3*b^2)] at hbig
  linarith

end CubicReturn
