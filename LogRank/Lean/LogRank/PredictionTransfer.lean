module

public import LogRank.PathConditioning

/-! Conditional XOR loss in nats. Repeated encodings and arbitrary
joint input laws are permitted, including zero-probability labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paths

open Finset Matrix
variable {X Y I : Type} {n m k r d : ℕ}

open Real
variable {μ : Bits n × Bits n → ℝ}

def first (μ : Bits n × Bits n → ℝ) (x : Bits n) := ∑ y, μ (x,y)
def second (μ : Bits n × Bits n → ℝ) (y : Bits n) := ∑ x, μ (x,y)

theorem marginal (h : Mass μ) :
    Mass (first μ) ∧ Mass (second μ) ∧
    ∀ x y, 0 < μ (x,y) → 0 < first μ x ∧ 0 < second μ y := by
  have hh := h.2
  rw [Fintype.sum_prod_type] at hh
  exact ⟨⟨fun _ => sum_nonneg fun _ _ => h.1 _,hh⟩,
    ⟨fun _ => sum_nonneg fun _ _ => h.1 _,by unfold second;rw [sum_comm,hh]⟩,
    fun x y hxy => ⟨sum_pos' (fun _ _ => h.1 _) ⟨y,mem_univ _,hxy⟩,
      sum_pos' (fun _ _ => h.1 _) ⟨x,mem_univ _,hxy⟩⟩⟩

def advantage (μ : Bits n × Bits n → ℝ) :=
  (∑ z, μ z * jointScore μ (first μ) (second μ) z) -
    ∑ z, μ z * loss (likelihood (prediction μ)) z

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

def signed (f : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => if f x y then -1 else 1

theorem signed_rank (f : X → Y → Bool) :
    (signed f).rank ≤ (bitMatrix f).rank + 1 := by
  classical
  let J := vecMulVec (fun _ : X => (1:ℝ)) (fun _ : Y => 1)
  let B := diagonal (fun _ : X => (2:ℝ)) * bitMatrix f
  have he : signed f = J - B := by
    ext x y
    cases h : f x y <;> norm_num [J,B,signed,diagonal_mul,vecMulVec_apply,h]
  rw [he,Nat.add_comm]
  exact (rank_sub J B).trans (Nat.add_le_add (rank_vecMulVec_le _ _) (rank_mul_le_right _ _))

theorem transfer (h : Mass μ) (l : Bits n → X) (r : Bits n → Y)
    (hf : ∀ x y, 0 < first μ x → 0 < second μ y → signed f (l x) (r y) = character x y) :
    advantage μ ≤ log ((bitMatrix f).rank + (1:ℝ)) := by
  obtain ⟨hp,hq,he⟩ := marginal h
  have hi := compare hp hq h he l r hf (valid_prediction h) (realized h)
  have hs : 0 < (signed f).rank := by
    obtain ⟨⟨x,y⟩,_,_⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := μ)
      (by rw [h.2];exact one_ne_zero)
    rw [← Matrix.finrank_span_range_col]
    have hv : (signed f).col (r y) ∈ Submodule.span ℝ (Set.range (signed f).col) :=
      Submodule.subset_span (Set.mem_range_self _)
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨_,hv⟩,fun hz => ?_⟩
    have hx : signed f (l x) (r y) = 0 := congrFun (congrArg Subtype.val hz) (l x)
    cases hc : f (l x) (r y) <;> simp [signed,hc] at hx
  exact hi.trans (Real.log_le_log (by positivity) (by exact_mod_cast signed_rank f))

end LogRank.Paths
