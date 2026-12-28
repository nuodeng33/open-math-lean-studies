module

public import StructureCompetition.PencilSelection.PairNormalization
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# Common input translations preserve joint feasibility and limits

PAIR-OBSTRUCTION.md §1. Translate every register of the same
program. Hasse coefficients give a direct finite sum for the limit,
using only a cap on the two readouts.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {V : Reg} {f g : ℝ[X]} {d m : ℕ}

theorem taylor_initial (a : ℝ) : initial.map (taylor a) = initial := by
  rw [initial,augment,Submodule.map_sup,Submodule.map_span,Submodule.map_span,
    Set.image_singleton,Set.image_singleton,taylor_one,map_one,taylor_X]
  apply augment_eq
  simpa using (show C a ∈ ℝ ∙ (1 : ℝ[X]) by
    simpa using mul_C_mem a (mem_span_singleton_self (1 : ℝ[X]) (R := ℝ)))

theorem Program.translate (h : Program initial m V) (a : ℝ) :
    Program initial m (V.map (taylor a)) := by
  induction h with
  | start => rw [taylor_initial]; exact Program.start
  | @gate n U p q _ hp hq ih =>
    rw [augment,Submodule.map_sup,Submodule.map_span,Set.image_singleton,taylor_mul]
    exact ih.gate (Submodule.mem_map.mpr ⟨p,hp,rfl⟩) (Submodule.mem_map.mpr ⟨q,hq,rfl⟩)

theorem Joint24.translate (h : Joint24 f g) (a : ℝ) :
    Joint24 (taylor a f) (taylor a g) := by
  obtain ⟨hf,hg,V,hV,hp,hq⟩ := h
  exact ⟨(natDegree_taylor _ _).trans_le hf,(natDegree_taylor _ _).trans_le hg,
    _,hV.translate a,Submodule.mem_map.mpr ⟨f,hp,rfl⟩,Submodule.mem_map.mpr ⟨g,hq,rfl⟩⟩

theorem StandardPair.translate (h : StandardPair f g) (a : ℝ) :
    StandardPair (taylor a f) (taylor a g) :=
  ⟨(leadingCoeff_taylor _ _).trans h.first.leadingCoeff,(natDegree_taylor _ _).trans h.deg1,
   (leadingCoeff_taylor _ _).trans h.second.leadingCoeff,(natDegree_taylor _ _).trans h.deg2⟩

theorem translated_row (h : f.natDegree ≤ d) (a : ℝ) (k : ℕ) :
    (taylor a f).coeff k =
      ∑ j ∈ Finset.range (d-k+1), ((j+k).choose k : ℝ)*f.coeff (j+k)*a^j := by
  have hd : (hasseDeriv k f).natDegree < d-k+1 := by
    have := natDegree_hasseDeriv_le f k
    omega
  simp only [taylor_coeff,eval_eq_sum_range' hd,hasseDeriv_coeff]

theorem CoeffLimit.translate {p : ℕ → ℝ[X]} {u : ℕ → ℝ} {a : ℝ}
    (h : CoeffLimit p f) (hu : Tendsto u atTop (𝓝 a)) (hf : f.natDegree ≤ d)
    (hd : ∀ᶠ n in atTop, (p n).natDegree ≤ d) :
    CoeffLimit (fun n => taylor (u n) (p n)) (taylor a f) := by
  intro k
  rw [translated_row hf]
  have ht := tendsto_finsetSum (Finset.range (d-k+1))
    (fun j _ => ((h (j+k)).const_mul ((j+k).choose k : ℝ)).mul (hu.pow j))
  apply ht.congr'
  filter_upwards [hd] with n hn
  exact (translated_row hn _ _).symm

def centerShift (f : ℝ[X]) := -(f.coeff 23)/24

theorem StandardPair.centered (h : StandardPair f g) :
    (taylor (centerShift f) f).coeff 23 = 0 := by
  rw [translated_row h.deg1.le]
  have he : f.coeff 24 = 1 := h.deg1 ▸ h.first.coeff_natDegree
  have hc : Nat.choose 24 23 = 24 := Nat.choose_succ_self_right 23
  rw [show 24-23+1 = 2 from rfl,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_zero,Nat.zero_add,Nat.choose_self,show 1+23 = 24 from rfl,hc,he]
  unfold centerShift
  push_cast
  ring

end
end StructureCompetition.PencilSelection
