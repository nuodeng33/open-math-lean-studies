module

public import LogRank.NimbusRead

/-! The full score can be bounded with the observed word energy and no comparison along the flow. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nimbus

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N j : ℕ}
    {u g : Key Z h → ℝ} {P : Op Z h} {V : Matrix (Key Z h) I ℝ}
    {r a b R ρ ε δ α μ η ξ : ℝ} {τ : T → ℝ} {old F : T → Op Z h}
open Mica
variable {A B C : Op Z h} {M D t R₀ R₁ : ℝ} {m l : ℕ}

def scalePrice (h l : ℕ) (δ ξ M D : ℝ) :=
  δ + exp (2*(h:ℝ)) * (160^h * ceilingAt h l ξ M D)

theorem scale_score (hf : Jade.Input m k α η ξ g P) (hu : Jade.Target P ε u)
    (hl : Jade.Active h l ε η) (he : kernel u * B = A) (hh : Contractive A)
    (hb : Cost B D) (hd : 0 ≤ D) (hm : Angle.mass A ≤ M) (δ : ℝ) :
    score h δ (physicalPacket (√(h:ℝ)*α) g) ((2:ℝ) • (A*Aᵀ)) ≤
      scalePrice h l δ ξ M D := by
  let Z₀ := ceilingAt h l ξ M D
  have hz : 0 ≤ Z₀ := ceiling_nn h l ξ M hd
  have he₀ : ∑ n ∈ range h, (2*(h:ℝ))^(n+1) / ((n+1).factorial:ℝ) ≤ exp (2*(h:ℝ)) := by
    apply le_trans _ (sum_le_exp_of_nonneg (by positivity) (h+1))
    rw [Finset.sum_range_succ']
    exact le_add_of_nonneg_right (by positivity)
  apply add_le_add le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_right he₀
    (show 0 ≤ (160:ℝ)^h * Z₀ by positivity))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [packet_gram hu.symm he,div_mul_eq_mul_div]
  have h₀ : i+1 ≤ h := mem_range.mp hi
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  exact (ceiling_read hf hu hl he hh hb hd hm (by omega) h₀).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h₀) hz)

end LogRank.Nimbus
