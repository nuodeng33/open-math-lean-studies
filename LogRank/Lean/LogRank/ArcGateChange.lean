module

public import LogRank.ArcGateDifference
public import LogRank.ArcGateCost

/-! The variation of the mixed gate pays the small parameter on at least one input. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

namespace GateProof

variable {t β : ℝ}

theorem sum_difference {I : Type} [Fintype I] {a b c a' b' c' : I → ℝ} {w : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : 0 ≤ β) (hw : 0 ≤ w)
    (ha : en (a-a') ≤ 4*β*w) (hd : en (b-b') ≤ 4*β*w) (hc : en (c-c') ≤ 32*β*w) :
    en ((t • a + t • b + (1/2:ℝ) • (t^2 • c)) -
        (t • a' + t • b' + (1/2:ℝ) • (t^2 • c'))) ≤ 1024*t^2*β*w := by
  rw [add_sub_add_comm,add_sub_add_comm,← smul_sub,← smul_sub,← smul_sub,← smul_sub]
  apply (sum_cost _ _ _).trans
  rw [en_factor,en_factor,en_factor]
  have ht₂ : 0 ≤ t^2 := sq_nonneg _
  have hi : (t^2)^2 ≤ t^2 := by
    rw [sq (t^2)]
    exact mul_le_of_le_one_right ht₂ (pow_le_one₀ ht ht')
  have hs := mul_le_mul hc hi (sq_nonneg _) (by positivity)
  linarith only [hs,mul_le_mul_of_nonneg_left ha ht₂,mul_le_mul_of_nonneg_left hd ht₂,
    show 0 ≤ t^2*β*w by positivity]

end GateProof

open GateProof in
theorem mixedGate_change {t β : ℝ} (hg : Moment.Contractive G)
    (hj : Moment.Contractive J) (hp : Moment.Contractive P)
    (hgj : G*J = G) (hgp : G*P = G) (hpg : P*G = G) (hpj : P*J = P)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : 0 ≤ β)
    (hm : PairCost (G*Arc.link Z d - G*Arc.link Z d*kronecker P P) β) :
    PairCost (mixedGate G J t - mixedGate G P t) (1024*t^2*β) := by
  intro x y
  have hl := pair_input (diffL hg hj hpg hpj ht ht' hb hm)
    (next_cost Z d) (first_cost Z d) zero_le_one (by positivity) x y
  have hr := pair_input (diffR hg hj hpg hpj ht ht' hb hm)
    (first_cost Z d) (next_cost Z d) zero_le_one (by positivity) x y
  have hh := pair_input (diffBoth hg hj hp hpj hb hm)
    (next_cost Z d) (next_cost Z d) zero_le_one (by positivity) x y
  rw [← mulVec_mulVec,kron_tens,sub_mulVec,one_mul,mul_one] at hl hr hh
  rw [sub_mulVec,mixed_apply hgj,mixed_apply hgp]
  exact sum_difference ht ht' hb (en_nn _) hl hr hh

end LogRank.Square.Fast.Arc
