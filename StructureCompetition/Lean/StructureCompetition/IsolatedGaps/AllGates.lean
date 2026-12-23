module

public import StructureCompetition.IsolatedGaps.Full

/-! Connecting the full affine image to the ordinary coefficient vector space. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set
open scoped Polynomial
noncomputable section

def baseSet (l : Level) (c : ℝ) : Set (VectorAt l.degree) :=
  saturate l.degree (InImage l c)

def added : (l : Level) → Set (VectorAt l.degree)
  | .six => ∅
  | .seven => ∅
  | .eight => saturate 56 (After .six 2)

def total (l : Level) (c : ℝ) := baseSet l c ∪ added l

variable {l : Level} {Y : ℝ[X]} {c : ℝ}

theorem Full.mem (h : Full l c Y) : coordinates (l.degree+1) Y ∈ baseSet l c := by
  obtain ⟨Q,hq,hd,a,b,r,ha,hr,rfl⟩ := h
  have hh := l.degree_pos
  have he : (C r * Q).natDegree = l.degree := (natDegree_C_mul hr).trans hd
  exact ⟨_,hq.scale r,he,nonzero_lead he (by omega),a,b,ha,by rw [C_mul_comp]⟩

lemma read_make (d : ℕ) (x : VectorAt d) : coordinates (d+1) (make x) = x :=
  funext (make_get x)

lemma leading_degree {d : ℕ} {x : VectorAt d} (ht : (make x).coeff d ≠ 0) :
    (make x).natDegree = d :=
  le_antisymm (by have := make_height x; omega) (le_natDegree_of_ne_zero ht)

lemma base_iff (l : Level) (c : ℝ) (x : VectorAt l.degree) :
    x ∈ baseSet l c ↔ Full l c (make x) := by
  constructor
  · rintro ⟨p,hp,hd,_,a,b,ha,rfl⟩
    have he := (comp_degree p ha b).trans hd
    rw [make_inv (Nat.lt_succ_of_le he.le)]
    exact ⟨p,hp,hd,a,b,1,ha,one_ne_zero,by rw [C_1,one_mul]⟩
  intro h
  simpa only [read_make] using h.mem

theorem added_thin (l : Level) : interior (closure (added l)) = ∅ := by
  cases l
  · simp [added]
  · simp [added]
  exact unrestricted_thin.empty

lemma exact_all {x : VectorAt l.degree} (hc : 1/2 ≤ |displacement l c|)
    (ht : (make x).coeff l.degree ≠ 0) : x ∈ baseSet l c :=
  (base_iff ..).mpr (every_exact hc (leading_degree ht))

end

end StructureCompetition.IsolatedGaps
