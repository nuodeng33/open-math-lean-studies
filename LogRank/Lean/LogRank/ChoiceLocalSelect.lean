module

public import LogRank.ChoiceLocalCenter

/-! A good coordinate supplies a nonempty reindexed list of actual retained words with small centered covariance. -/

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

variable [Fintype D] [Nonempty D] [Fintype T] [Nonempty T] [Fintype I]
  {a : T → D → D → ℝ} {u : Fin m}
  {S : Finset (Words m (T × D))} {P : Matrix ↥S I ℝ}

theorem select (ha : Family a) (hM : 0 < M)
    (hs : M / Real.sqrt (Fintype.card T:ℝ) ≤ 1/8)
    (hp : ∀ i, P i ⬝ᵥ P i = 1) (he : Easy M (pad S P) u) :
    ∃ (Z : Type) (_ : Fintype Z) (_ : Nonempty Z) (e : Z → ↥S),
      SlotMix.deviation (fun i => readAt a u (e i).val) (P.submatrix e id) ≤ 1/4 := by
  obtain ⟨p,hh,ht,he⟩ := he
  have h := center_bound ha hM hs he
  rw [pad_pull] at ht h
  have hu (i : support S p) :
      P.submatrix (recover S p) id i ⬝ᵥ P.submatrix (recover S p) id i = 1 :=
    hp (recover S p i)
  have hq := unpad (readAt a u) hu ht h
  refine ⟨↥(support S p),inferInstance,(positive hu ht).to_subtype,recover S p,?_⟩
  have hw (i : support S p) : readAt a u (recover S p i).val = readAt a u i.val := by
    change a (p i.val u).1 (p i.val u).2 = _
    rw [hh]
    rfl
  simpa only [hw] using hq

end LogRank.ChoiceLocal
