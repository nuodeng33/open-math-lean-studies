module

public import LogRank.JetDegree

/-! Compatibility of the unshuffle operator with products of coefficient vectors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

theorem kron_tens {I J K L : Type} [Fintype I] [Fintype J]
    (A : Matrix K I ℝ) (B : Matrix L J ℝ) (x : I → ℝ) (y : J → ℝ) :
    kronecker A B *ᵥ tens x y = tens (A *ᵥ x) (B *ᵥ y) := by
  funext ⟨u,v⟩
  simp only [mulVec,dotProduct,tens,Fintype.sum_prod_type,Finset.sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change A u i * B v j * (x i * y j) = _
  ring

variable [Fintype Z]

theorem cut_merge_entry (a b : Key Z d) (h : a.val.length + b.val.length ≤ d)
    (u : Duo Z d) :
    (cut Z d * merge Z d) u (a,b) =
    (pairMerge Z d * kronecker (cut Z d) (cut Z d)) u (a,b) :=
  congrFun (cut_merge a b h) u

variable {k l : ℕ} {p q : Key Z d → ℝ}

theorem Fits.cut (h : Fits p q) :
    Jet.cut Z d *ᵥ concat p q =
    pairMerge Z d *ᵥ tens (Jet.cut Z d *ᵥ p) (Jet.cut Z d *ᵥ q) := by
  rw [concat,mulVec_mulVec,← kron_tens,mulVec_mulVec]
  funext u
  simp only [mulVec,dotProduct]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  by_cases ha : p a = 0
  · simp [tens,ha]
  by_cases hb : q b = 0
  · simp [tens,hb]
  rw [cut_merge_entry a b (h a b ha hb)]

theorem cut_concat (hp : DegreeLE p k) (hq : DegreeLE q l) (h : k+l ≤ d) :
    cut Z d *ᵥ concat p q =
    pairMerge Z d *ᵥ tens (cut Z d *ᵥ p) (cut Z d *ᵥ q) :=
  (hp.fits hq h).cut

end LogRank.Jet
