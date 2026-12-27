module

public import RA18.SparseCrossProducts
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On any null direction of a tight set, the price identities also hold for the coordinates leaving that set. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Universal
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

variable [DecidableEq ι] {T S : Finset ι} {x y : Fin r → ℝ}

omit [DecidableEq ι] in
private theorem one_read (hi : Wins A w T) (hx : gap A w T x = 0) (y : Fin r → ℝ) :
    (∑ i ∈ T, mixed A x y i) = ∑ i, w i * mixed A x y i := by
  have hh := gap_translate (fun z => sub_nonneg.mpr (hi z)) hx y 1
  rw [one_smul] at hh
  have he : 2 * (∑ i ∈ T, mixed A x y i) - 2 * (∑ i, w i * mixed A x y i) =
      gap A w T (y+x) - gap A w T y - gap A w T x := by
    have ht (U : Finset ι) (d : ι → ℝ) :
        2 * (∑ i ∈ U, d i * mixed A x y i) =
        (∑ i ∈ U, d i * ((A *ᵥ (y+x)) i)^2) - (∑ i ∈ U, d i * ((A *ᵥ y) i)^2) -
        ∑ i ∈ U, d i * ((A *ᵥ x) i)^2 := by
      simp only [mixed,mulVec_add,Pi.add_apply,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have ht' := ht T (fun _ => 1)
    simp only [one_mul] at ht'
    unfold gap cost
    linarith only [ht',ht univ w]
  linarith only [he,hx,hh]

theorem same_read (hi : Wins A w T) (hx : gap A w T x = 0)
    (hw : Wins A w S) (hy : gap A w S y = 0) :
    (∑ i ∈ S \ T, mixed A x y i) = ∑ i ∈ T \ S, mixed A x y i := by
  have ht := one_read hi hx y
  have hs := one_read hw hy x
  have hc : mixed A y x = mixed A x y := funext fun i => mul_comm _ _
  rw [hc] at hs
  have he := congrArg (fun R : Finset ι => ∑ i ∈ R, mixed A x y i)
    (union_sdiff_symm (s := S) (t := T))
  simp only [sum_union disjoint_sdiff] at he
  linarith only [he,ht,hs]

namespace Data
variable (Q : Data A w)

theorem omitted (i : ι) :
    ∑ S, Q.p S * (if i ∉ S.val then (Q.val i S)^2 else 0) = 1-w i := by
  have he (S : Tests A w) :
      Q.p S * (if i ∉ S.val then (Q.val i S)^2 else 0) =
      (1-w i) * (Q.p S * (Q.val i S)^2) - Q.p S * (Q.dev i S * Q.val i S) := by
    unfold dev Joint.select
    by_cases hi : i ∈ S.val <;> simp [hi] <;> ring
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,
    show (∑ S, Q.p S * (Q.val i S)^2) = 1 from Q.cert.unit i,Q.centered,mul_one,sub_zero]

theorem inward (hi : Wins A w T) (hx : gap A w T x = 0) :
    (∑ S, Q.p S * (∑ i ∈ T \ S.val, mixed A x (Q.z S) i)^2) ≤
      sq (left A w Tᶜ *ᵥ x) * ∑ i, w i := by
  have he (S : Tests A w) := same_read hi hx (mem_tight.mp S.property).2 (Q.null S)
  simp_rw [← he]
  exact Q.outward T x hx.le

theorem inward_energy (hx : gap A w T x = 0) :
    (∑ S, Q.p S * ∑ i ∈ T \ S.val, (mixed A x (Q.z S) i)^2) =
      sq (left A w Tᶜ *ᵥ x) := by
  have hz := Q.slack Tᶜ x
  conv_lhs at hz => rw [compl_compl,hx]
  rw [← sub_eq_zero.mp hz.symm]
  have hq : sq (right A w Tᶜ *ᵥ x) = ∑ i ∈ T, (1-w i) * ((A *ᵥ x) i)^2 := by
    simp only [sq,right_eval,mul_pow,Real.sq_sqrt (sub_pos.mpr
      (below_one Q.hm.pos Q.budget _)).le]
    rw [show (∑ i : ↥Tᶜᶜ, (1-w i.val) * ((A *ᵥ x) i.val)^2) =
      ∑ i ∈ Tᶜᶜ, (1-w i) * ((A *ᵥ x) i)^2 from
        sum_attach Tᶜᶜ (fun i => (1-w i) * ((A *ᵥ x) i)^2),compl_compl]
  rw [hq]
  simp_rw [sdiff_eq_filter, sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Q.omitted i,sum_mul]
  refine sum_congr rfl fun S _ => ?_
  unfold mixed val
  split <;> ring

end Data

end RA18.Weight.Universal
