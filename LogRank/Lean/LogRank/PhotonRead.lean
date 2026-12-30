module

public import LogRank.PhotonCount
public import LogRank.HaloNormalize

/-! A common family of exact maps bounds the number of actual row profiles. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StatePick
variable {X Y I J : Type} {r k d n m : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ} {S T U : Finset X} {z : Matrix X I ℝ}
variable {A B D P Q : Matrix I I ℝ}

variable [Fintype I] [Fintype J]

def fraction (a : ℝ) : ℝ := 4/(1+√a)^2

theorem frac_pos (a : ℝ) : 0 < fraction a := by unfold fraction; positivity

theorem frac_le (ha : 1 ≤ a) : fraction a ≤ 1 := by
  have he : 1 ≤ √a := by rw [Real.one_le_sqrt];exact ha
  rw [fraction,div_le_one (by positivity)]
  nlinarith

theorem unit_tests (z : X → I → ℝ) (u : X → J → ℝ) (L : Y → Matrix J I ℝ)
    (h : Halo.Reads f z u L a) (ha : 1 ≤ a) (hz : ∀ i, z i ⬝ᵥ z i = 1) :
    ∃ ψ : Matrix X (J ⊕ I) ℝ, Tests f ψ (fraction a) := by
  obtain ⟨v,hv,hg⟩ := decode z u L ha hz h.output h.cost h.read
  exact ⟨Matrix.of v,hv,hg⟩

theorem pad (z : X → I → ℝ) (u : X → J → ℝ) (L : Y → Matrix J I ℝ)
    (h : Halo.Reads f z u L a) (ha : 0 ≤ a) :
    ∃ z' : X → I ⊕ Unit → ℝ, ∃ L' : Y → Matrix J (I ⊕ Unit) ℝ,
      Halo.Reads f z' u L' a ∧ ∀ x, z' x ⬝ᵥ z' x = 1 := by
  let v (x : X) := Sum.elim (z x) (fun _ : Unit => √(1-z x ⬝ᵥ z x))
  let T (y : Y) := Matrix.fromCols (L y) (0 : Matrix J Unit ℝ)
  have hv (x : X) : v x ⬝ᵥ v x = 1 := by
    change (∑ i, v x i * v x i) = _
    rw [Fintype.sum_sum_type]
    change z x ⬝ᵥ z x + (∑ _ : Unit, √(1-z x ⬝ᵥ z x) * √(1-z x ⬝ᵥ z x)) = 1
    simp [Real.mul_self_sqrt (sub_nonneg.mpr (h.input x))]
  have he (y : Y) (w : I ⊕ Unit → ℝ) : T y *ᵥ w = L y *ᵥ (w ∘ Sum.inl) := by
    unfold T
    rw [Matrix.fromCols_mulVec,zero_mulVec,add_zero]
  refine ⟨v,T,⟨fun i => (hv i).le,h.output,?_,?_⟩,hv⟩
  · intro y w
    rw [he]
    apply (h.cost _ _).trans
    apply mul_le_mul_of_nonneg_left _ ha
    rw [dotProduct,dotProduct,Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Angle.nn (w ∘ Sum.inr))
  intro y i
  rw [he]
  exact h.read y i

theorem all_tests (z : X → I → ℝ) (u : X → J → ℝ) (L : Y → Matrix J I ℝ)
    (h : Halo.Reads f z u L a) (ha : 1 ≤ a) :
    ∃ ψ : Matrix X (J ⊕ (I ⊕ Unit)) ℝ, Tests f ψ (fraction a) := by
  obtain ⟨w,M,hr,hw⟩ := pad z u L h (zero_le_one.trans ha)
  exact unit_tests w u M hr ha hw

end LogRank.Photon
