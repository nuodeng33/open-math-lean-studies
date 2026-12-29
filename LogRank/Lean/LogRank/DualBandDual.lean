module

public import LogRank.DualBandWords

/-! Separate a linear space with a prescribed dual norm. A second direction can be killed at codimension at least two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DualBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure RealMenu StructureCompetition
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

open Module

variable [Fintype X] {U V : Submodule ℝ (X → ℝ)}

def Normal (U : Submodule ℝ (X → ℝ)) (x : X → ℝ) (r : ℝ) :=
  (∑ i, |x i|) = r ∧ ∀ v ∈ U, ∑ i, x i * v i = 0

theorem normal (h : finrank ℝ U < Fintype.card X) {r : ℝ} (hr : 0 < r) :
    ∃ x, Normal U x r := by
  have hu : U < ⊤ := Submodule.lt_top_of_finrank_lt_finrank (by simpa using h)
  obtain ⟨L,hL,hU⟩ := U.exists_le_ker_of_lt_top hu
  let u (i : X) := L (Pi.basisFun ℝ X i)
  have eq (v : X → ℝ) : ∑ i, u i*v i = L v := by
    simpa only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,mul_comm,u] using
      congrArg L ((Pi.basisFun ℝ X).sum_repr v)
  have hm : 0 < ∑ i, |u i| := by
    by_contra! he
    have hz := le_antisymm he (sum_nonneg fun _ _ => abs_nonneg _)
    have hn (i : X) : u i = 0 := abs_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hz i (mem_univ i))
    apply hL
    ext v
    simp [← eq,hn]
  let T := r/(∑ i, |u i|)
  have ht : 0 < T := div_pos hr hm
  refine ⟨fun i => T*u i,?_,fun v hv => ?_⟩
  · simp only [abs_mul,abs_of_pos ht,← mul_sum]
    exact div_mul_cancel₀ _ hm.ne'
  simp only [mul_assoc,← mul_sum,eq,LinearMap.mem_ker.mp (hU hv),mul_zero]

theorem normal_kill (h : finrank ℝ U+1 < Fintype.card X) (v : X → ℝ) :
    ∃ x, Normal U x 4 ∧ ∑ i, x i*v i = 0 := by
  let L := Submodule.span ℝ ({v} : Set (X → ℝ))
  have hh : finrank ℝ L ≤ 1 :=
    (finrank_span_le_card (R := ℝ) ({v} : Set (X → ℝ))).trans (by simp)
  have he := Submodule.finrank_sup_add_finrank_inf_eq U L
  obtain ⟨x,hx,hx'⟩ := normal (U := U ⊔ L) (by omega) (show (0:ℝ) < 4 by norm_num)
  have hv : v ∈ L := Submodule.subset_span (Set.mem_singleton _)
  exact ⟨x,⟨hx,fun _ hw => hx' _ (Submodule.mem_sup_left hw)⟩,hx' _ (Submodule.mem_sup_right hv)⟩

end LogRank.DualBand
