module

public import TR03.Predict
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Selection of a common weighted set for two real decompositions of the
identity. We use a double barrier as in the deterministic sparsification
argument of Boutsidis, Drineas and Magdon-Ismail (2011). -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Dual
open Matrix Finset
variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] {A : Sq ι} {B : Sq κ}

open scoped Matrix.Norms.L2Operator

variable {k : ℕ}

def large (l : ν → ℝ) (k : ℕ) (c : ℝ) : Prop :=
  ∃ V : Ortho ν, ∀ I : Pick ν k, ∀ T : Matrix I.val ν ℝ,
    let Z := 1 - inc I.val * T
    c ≤ (Zᵀ * gram l V * Z).trace

theorem large_of_le {l : ν → ℝ} (hl : Positive l) (hk : k ≤ Fintype.card ν)
    {c : ℝ} (hc : c ≤ x k l) : large l k c := by
  obtain ⟨V,hv⟩ := (le_x_iff hl hk _).mp hc
  refine ⟨V,fun I T => ?_⟩
  have hh := (loss_minimal (gram_pos hl V) I.val 1 T).trace_nonneg
  rw [transpose_one,Matrix.one_mul,Matrix.mul_one,trace_sub,sub_nonneg] at hh
  exact (hv I).trans hh

theorem closed_large (l : ν → ℝ) (k : ℕ) (c : ℝ) :
    IsClosed {t : ℝ | large (fun i => l i+t) k c} := by
  let S := {p : ℝ × Ortho ν | ∀ I : Pick ν k, ∀ T : Matrix I.val ν ℝ,
    let Z := 1 - inc I.val * T
    c ≤ (Zᵀ * gram (fun i => l i+p.1) p.2 * Z).trace}
  have hh : IsClosed S := by
    unfold S
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun I => isClosed_iInter fun T => ?_
    let Z := 1 - inc I.val * T
    have hg : Continuous fun p : ℝ × Ortho ν => gram (fun i => l i+p.1) p.2 := by
      simp_rw [gram_add]
      have hv : Continuous fun p : ℝ × Ortho ν => p.2.val :=
        continuous_subtypeVal.comp continuous_snd
      exact ((hv.matrix_transpose.matrix_mul continuous_const).matrix_mul hv).add
        (continuous_fst.smul continuous_const)
    exact isClosed_le continuous_const
      (((continuous_const (y := Zᵀ)).matrix_mul hg).matrix_mul continuous_const).matrix_trace
  have he : {t : ℝ | large (fun i => l i+t) k c} = Prod.fst '' S := by
    ext t
    constructor
    · rintro ⟨V,hv⟩
      exact ⟨(t,V),hv,rfl⟩
    rintro ⟨⟨s,V⟩,hv,rfl⟩
    exact ⟨V,hv⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hh

theorem large_zero (l : ν → ℝ) {c : ℝ} (hk : k ≤ Fintype.card ν)
    (hp : ∀ i, 0 ≤ l i) (h : ∀ t : ℝ, 0 < t → c ≤ x k (fun i => l i+t)) :
    large l k c := by
  have hs : Set.Ioi 0 ⊆ {t : ℝ | large (fun i => l i+t) k c} := by
    intro t ht
    exact large_of_le (fun i => add_pos_of_nonneg_of_pos (hp i) ht) hk (h t ht)
  have hz := closure_minimal hs (closed_large l k c)
    (show (0:ℝ) ∈ closure (Set.Ioi 0) by rw [closure_Ioi]; exact le_rfl)
  change large (fun i => l i+0) k c at hz
  simpa only [add_zero] using hz

end TR03.Dual
