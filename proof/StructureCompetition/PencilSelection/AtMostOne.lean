module

public import StructureCompetition.PencilSelection.GenericSelection

/-!
# Nearby pencils have at most one common root

ONE-DIRECTION-SHARED.md §3. Even a moving pair whose first member
is not a product has at most one finite common zero of the tests.
Use one interpolation column with nine forced sample zeros.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def sampleSet := Finset.univ.image (fun i : Fin 10 => sampleAt i.val)

def sampleSpan (p q : ℝ[X]) (c : Fin 10 → ℝ) :=
  ∑ j, sampleTerm p q j*C (c j)

variable {p q : ℝ[X]} {x y : ℝ}

theorem sampleSet_card : sampleSet.card = 10 := by
  have hi : Function.Injective (fun i : Fin 10 => sampleAt i.val) :=
    fun _ _ he => Fin.ext (sampleAt_injective he)
  rw [sampleSet,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

theorem sampleSpan_zero (hp : p.eval x = 0) (hq : q.eval x = 0) (c : Fin 10 → ℝ) :
    (sampleSpan p q c).eval x = 0 := by
  rw [sampleSpan,eval_finsetSum]
  exact Finset.sum_eq_zero fun i _ => by rw [eval_mul,sample_zero hp hq,zero_mul]

theorem sampleSpan_fill (h : (sampleMatrix p q).det ≠ 0) (b : Fin 10 → ℝ) :
    ∃ c : Fin 10 → ℝ, ∀ i : Fin 10, (sampleSpan p q c).eval (sampleAt i.val) = b i := by
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  obtain ⟨c,hc⟩ := hs b
  refine ⟨c,fun i => ?_⟩
  simp only [sampleSpan,eval_finsetSum,eval_mul,eval_C]
  exact congrFun hc i

theorem sampleSet_avoids (h : (sampleMatrix p q).det ≠ 0)
    (hp : p.eval x = 0) (hq : q.eval x = 0) : x ∉ sampleSet := by
  intro hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨c,hc⟩ := sampleSpan_fill h (fun _ => 1)
  exact zero_ne_one ((sampleSpan_zero hp hq c).symm.trans (hc i))

theorem sample_at_most_one (hp : p.natDegree ≤ 7) (hq : q.natDegree ≤ 5)
    (h : (sampleMatrix p q).det ≠ 0) (h₁ : p.eval x = 0) (h₂ : q.eval x = 0)
    (h₃ : p.eval y = 0) (h₄ : q.eval y = 0) : x=y := by
  classical
  by_contra hn
  obtain ⟨c,hc⟩ := sampleSpan_fill h (fun i => if i=0 then 1 else 0)
  have hs : sampleSpan p q c ≠ 0 := by
    intro he
    have hz := hc 0
    rw [he,eval_zero,ite_eq_left rfl] at hz
    exact zero_ne_one hz
  have ht : (sampleSpan p q c).natDegree ≤ 10 :=
    natDegree_sum_le_of_forall_le _ _ (fun j _ =>
      (natDegree_mul_C_le ..).trans (sample_degree hp hq j))
  let S := sampleSet.erase (sampleAt 0)
  have hy : y ∉ S := fun he => sampleSet_avoids h h₃ h₄ (Finset.mem_of_mem_erase he)
  have hx : x ∉ insert y S := by
    rw [Finset.mem_insert]
    exact not_or.mpr ⟨hn,fun he => sampleSet_avoids h h₁ h₂ (Finset.mem_of_mem_erase he)⟩
  have hr : (insert x (insert y S)).val ⊆ (sampleSpan p q c).roots := by
    intro u hu
    apply (Polynomial.mem_roots hs).mpr
    rcases Finset.mem_insert.mp (show u ∈ insert x (insert y S) from hu) with rfl|hu
    · exact sampleSpan_zero h₁ h₂ c
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact sampleSpan_zero h₃ h₄ c
    obtain ⟨hb,hm⟩ := Finset.mem_erase.mp hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    exact (hc i).trans (ite_eq_right (fun he => hb (by rw [he];rfl)))
  have hd := card_le_degree_of_subset_roots hr
  have hh : sampleAt 0 ∈ sampleSet := Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
  rw [Finset.card_insert_of_notMem hx,Finset.card_insert_of_notMem hy,
    show S=sampleSet.erase (sampleAt 0) from rfl,Finset.card_erase_of_mem hh,sampleSet_card] at hd
  omega

end
end StructureCompetition.PencilSelection
