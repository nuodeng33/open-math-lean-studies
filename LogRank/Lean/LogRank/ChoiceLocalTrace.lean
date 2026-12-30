module

public import LogRank.ChoiceLocalPad

/-! Discarding the zero rows after any reindexing leaves genuine observations from the original retained set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceLocal

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle SlotEntropy PairLaw SlotMove SlotMix SlotVariance PairBlock ChoiceWeight
open scoped Kronecker
variable {D T : Type} {s j ℓ : ℕ} {M t ε p : ℝ}

variable [Fintype X] [Fintype I] {U : Finset X} {P : Matrix ↥U I ℝ}

theorem trace_eq (hp : ∀ i, P i ⬝ᵥ P i = 1) :
    ChoiceWeight.total (pad U P) = PairLaw.prob U := by
  rcases U.eq_empty_or_nonempty with he|he
  · have h₀ : pad U P = 0 := by ext i j; simp [pad,he]
    rw [h₀]
    simp [ChoiceWeight.total,PairLaw.prob,density,he]
  have : Nonempty ↥U := he.to_subtype
  rw [ChoiceWeight.total,pad_density he,trace_smul,density_trace hp,smul_eq_mul,mul_one]

theorem positive (hp : ∀ i, P i ⬝ᵥ P i = 1) (ht : 0 < ChoiceWeight.total (pad U P)) :
    U.Nonempty := by
  rw [trace_eq hp,PairLaw.prob] at ht
  by_contra hn
  simp [not_nonempty_iff_eq_empty.mp hn] at ht

def support (U : Finset Y) (p : X → Y) : Finset X := univ.filter fun x => p x ∈ U

def recover (U : Finset Y) (p : X → Y) : ↥(support U p) → ↥U :=
  fun x => ⟨p x.val,(mem_filter.mp x.property).2⟩

omit [Fintype I] in
theorem pad_pull {S : Finset Y} (A : Matrix ↥S I ℝ) (p : X → Y) :
    (pad S A).submatrix p id = pad (support S p) (A.submatrix (recover S p) id) := by
  ext x i
  by_cases hx : p x ∈ S
  · have hs : x ∈ support S p := mem_filter.mpr ⟨mem_univ _,hx⟩
    simp [pad,hx,hs,recover]
  have hs : x ∉ support S p := fun h => hx (mem_filter.mp h).2
  simp [pad,hx,hs]

end LogRank.ChoiceLocal
