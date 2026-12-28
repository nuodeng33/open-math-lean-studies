module

public import LogRank.BinaryTransfer

/-! Use the actual probability of equal bits at each context.
Null contexts are allowed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paths

open Finset Matrix
variable {X Y I : Type} {n m k r d : ℕ}

open Real
variable {μ : Bits n × Bits n → ℝ}

open scoped Classical in
def block (i : Fin n) (x y : Bits n) :=
  univ.filter fun z : Bits n × Bits n => Context i x y z.1 z.2

def equalPart (i : Fin n) (x y : Bits n) :=
  (block i x y).filter fun z => z.1 i = z.2 i

def prediction (μ : Bits n × Bits n → ℝ) : Forecast n :=
  fun i x y => (∑ z ∈ equalPart i x y, μ z) / (∑ z ∈ block i x y, μ z)

theorem ctx_eq {x y x' y' : Bits n} {i : Fin n} (h : Context i x y x' y') :
    block i x y = block i x' y' := by
  classical
  ext z
  simp only [block,mem_filter,mem_univ,true_and]
  exact ⟨fun h₁ => ⟨fun j hj => (h.1 j hj).symm.trans (h₁.1 j hj),
    fun j hj => (h.2 j hj).symm.trans (h₁.2 j hj)⟩,fun h₁ =>
    ⟨fun j hj => (h.1 j hj).trans (h₁.1 j hj),fun j hj => (h.2 j hj).trans (h₁.2 j hj)⟩⟩

theorem valid_prediction (hm : Mass μ) : Valid (prediction μ) := by
  refine ⟨fun i x y => ?_,fun i x y x' y' h => by unfold prediction equalPart; rw [ctx_eq h]⟩
  have hn := fun (z : Bits n × Bits n) (_ : z ∈ block i x y) => hm.1 z
  have hp := sum_nonneg hn
  have he : (∑ z ∈ equalPart i x y, μ z) ≤ (∑ z ∈ block i x y, μ z) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hm.1 j)
  refine ⟨div_nonneg (sum_nonneg fun i _ => hm.1 i) hp,?_⟩
  rcases hp.eq_or_lt with h|h
  · simp [prediction,← h]
  exact div_le_one_of_le₀ he h.le

theorem realized (hm : Mass μ) (x y : Bits n) (he : 0 < μ (x,y)) (i : Fin n) :
    0 < likelihood (prediction μ) i x y := by
  classical
  have hx : (x,y) ∈ block i x y := mem_filter.mpr
    ⟨mem_univ _,fun _ _ => rfl,fun _ _ => rfl⟩
  have hb := sum_pos' (fun j _ => hm.1 j) ⟨(x,y),hx,he⟩
  unfold likelihood prediction ticket
  split
  next h =>
    exact div_pos (sum_pos' (fun j _ => hm.1 j)
      ⟨(x,y),mem_filter.mpr ⟨hx,h⟩,he⟩) hb
  next h =>
    have hd : equalPart i x y ⊆ block i x y := filter_subset _ _
    have hv : (x,y) ∈ block i x y \ equalPart i x y := mem_sdiff.mpr
      ⟨hx,fun hz => h (mem_filter.mp hz).2⟩
    have hu := sum_pos' (fun j _ => hm.1 j) ⟨(x,y),hv,he⟩
    rw [sum_sdiff_eq_sub hd] at hu
    exact sub_pos.mpr ((div_lt_one hb).mpr (sub_pos.mp hu))

end LogRank.Paths
