module

public import AScalar.Quartics

/-! MEAN-PAIR §4. Absorb a free readout on the fifth product into the two last constants. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


lemma absorb (h₁ : (1 : ℝ[X]) ∈ V) (hf : f ∈ V) (hg : g ∈ V) (hw : w ∈ V)
    (hα : α ≠ 0) (μ : ℝ) (Q : ℝ[X]) :
    ∃ P ∈ V, ∃ R ∈ V, ∃ S ∈ V,
      w+C μ*Q+C α*((Q+f)*(Q+g)) = C α*((Q+P)^2-R^2+S) := by
  let t := (1:ℝ)/2
  let k := μ/(2*α)
  have hhalf : 2*C t = (1 : ℝ[X]) := by
    rw [show (2 : ℝ[X]) = C 2 by rw [map_ofNat],←map_mul,show 2*t=1 by norm_num [t],map_one]
  have hk : 2*C α*C k = (C μ : ℝ[X]) := by
    rw [show (2 : ℝ[X]) = C 2 by rw [map_ofNat],←map_mul,←map_mul]
    congr 1
    exact mul_div_cancel₀ μ (mul_ne_zero (by norm_num) hα)
  have hi : C α*C α⁻¹ = (1 : ℝ[X]) := by rw [←map_mul,mul_inv_cancel₀ hα,map_one]
  let P := C t*(f+g)+C k
  let R := C t*(f-g)
  let S := C α⁻¹*w-C k*(f+g)-C (k^2)
  refine ⟨P,V.add_mem (cMul _ (V.add_mem hf hg)) (const_mem h₁ _),
    R,cMul _ (V.sub_mem hf hg),S,V.sub_mem (V.sub_mem (cMul _ hw)
      (cMul _ (V.add_mem hf hg))) (const_mem h₁ _),?_⟩
  have hplus : Q+P+R = Q+f+C k := by
    unfold P R
    linear_combination f * hhalf
  have hminus : Q+P-R = Q+g+C k := by
    unfold P R
    linear_combination g * hhalf
  rw [sq_sub_sq,hplus,hminus]
  unfold S
  rw [map_pow]
  linear_combination -w * hi - Q * hk

lemma last_readout (h₁ : (1 : ℝ[X]) ∈ V) (hv : Cap V 12)
    (hq : Top 16 Q) (hy : Via (addRow V Q) 16 16 Y)
    (hp : p ∈ Y) (dp : p.natDegree = 32) :
    ∃ α : ℝ, α ≠ 0 ∧ ∃ P ∈ V, ∃ R ∈ V, ∃ S ∈ V,
      p = C α*((Q+P)^2-R^2+S) := by
  obtain ⟨F,hF,G,hG,mF,mG,dF,dG,rfl⟩ := hy
  have hF' := high_rep hv hF (by omega) mF hq.monic
  have hG' := high_rep hv hG (by omega) mG hq.monic
  obtain ⟨v,hv₀,α,he⟩ := splitRow hp
  have hα : α ≠ 0 := by
    intro hz
    have hv₁ := hv.add hq.cap v hv₀
    rw [hz,zero_smul,add_zero] at he
    rw [he] at dp
    omega
  obtain ⟨w,hw,μ,hw'⟩ := splitRow hv₀
  obtain ⟨P,hP,R,hR,S,hS,hs⟩ := absorb h₁ hF' hG' hw hα μ Q
  refine ⟨α,hα,P,hP,R,hR,S,hS,?_⟩
  rw [he,hw',smul_eq_C_mul,smul_eq_C_mul,←hs,add_sub_cancel,add_sub_cancel]

end
end MultiplicationBudget.AScalar
