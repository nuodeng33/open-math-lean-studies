module

public import StructureCompetition.IsolatedGaps.Genuine

/-! Persistence of an ambient open miss under both thin and thick additions. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set Topology Filter RealProjection
open scoped Polynomial
noncomputable section

def sample (l : Level) := coordinates (l.degree+1) (header l 3 1)
def enhanced (l : Level) (c : ℝ) (S : Set (VectorAt l.degree)) :=
  total l c ∪ genuine l ∪ S

variable {l : Level} {c : ℝ} {S : Set (VectorAt l.degree)}

lemma sample_make (l : Level) : make (sample l) = header l 3 1 :=
  make_inv (Nat.lt_succ_of_le (header_rows l 3 1).degree.le)

theorem sample_missed (h : |displacement l c| < 1/2) :
    sample l ∉ closure (baseSet l c) := by
  have hy := header_rows l 3 1
  have ht : (make (sample l)).coeff l.degree ≠ 0 := by rw [sample_make,hy.top]; exact one_ne_zero
  have hb : betaRow l.degree (make (sample l)) ≠ 0 := by
    rw [sample_make,fixed_third hy]
    exact one_ne_zero
  apply open_at_miss ht hb
  rw [localData,sample_make,fixed_canonical hy,exactImage,mem_ofPred_eq,hy.encode_decode,
    image_test hy,center_miss]
  exact h

lemma dense_union {X : Type*} [TopologicalSpace X] {A B : Set X} (hb : IsNowhereDense B)
    (h : Dense (A ∪ B)) : Dense A := by
  intro x
  by_contra hx
  have he : (closure A)ᶜ ⊆ closure B := by
    intro y hy
    have hh := h y
    rw [closure_union] at hh
    exact hh.resolve_left hy
  have hm := interior_maximal he isClosed_closure.isOpen_compl (show x ∈ (closure A)ᶜ from hx)
  rw [show interior (closure B) = ∅ from hb] at hm
  exact Set.notMem_empty _ hm

theorem enhanced_dense (hs : sample l ∉ closure S) :
    Dense (enhanced l c S) ↔ 1/2 ≤ |displacement l c| := by
  constructor
  · intro h
    by_contra! hc
    have hn : IsNowhereDense (added l ∪ genuine l) :=
      IsNowhereDense.union (added_thin l) (genuine_thin l).empty
    have he : enhanced l c S = (baseSet l c ∪ S) ∪ (added l ∪ genuine l) := by
      rw [enhanced,total]
      ext
      simp only [mem_union]
      tauto
    rw [he] at h
    have ht := dense_union hn h (sample l)
    rw [closure_union] at ht
    exact hs (ht.resolve_left (sample_missed hc))
  exact fun hh => ((total_dense l c).mpr hh).mono
    (subset_union_left.trans subset_union_left)

theorem genuine_dense (l : Level) (c : ℝ) :
    Dense (total l c ∪ genuine l) ↔ 1/2 ≤ |displacement l c| := by
  simpa only [enhanced,union_empty] using
    (enhanced_dense (c := c) (S := ∅) (l := l) (by simp))

end

end StructureCompetition.IsolatedGaps
