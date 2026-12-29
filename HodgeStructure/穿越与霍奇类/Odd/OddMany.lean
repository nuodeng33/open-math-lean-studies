import OddRules
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace OddCube
variable {V W : Type}

variable {n : ℕ} {ι : Type}

theorem allCodes (G : Game ι n) :
    ∃ f : Request ι n ↪ Domain n, (∀ p, Wins G p (f p)) ∧
      ∀ p q, f p ≠ -f q := by
  let f := fun p => Classical.choose (realize G p)
  have hw (p) : Wins G p (f p) := Classical.choose_spec (realize G p)
  have hi : Function.Injective f := by
    intro p q h
    exact sameRequest (hw p) (by rw [h]; exact hw q)
  refine ⟨⟨f,hi⟩,hw,?_⟩
  intro p q e
  change f p = -f q at e
  exact noOpposite (hw q) (p:=q) (q:=p) (by rw [←e]; exact hw p)

theorem codeNumber [Fintype ι] (n : ℕ) :
    Fintype.card (Request ι n) = (Fintype.card ι)^(n+1)*2^n := by
  classical
  simp [Request]

theorem manyTies [Fintype ι] (G : Game ι n) :
    ∃ f : Fin ((Fintype.card ι)^(n+1)*2^n) ↪ Domain n,
      (∀ i, ∃ p, Wins G p (f i)) ∧ ∀ i j, f i ≠ -f j := by
  classical
  obtain ⟨g,hg,ho⟩ := allCodes G
  let e := (Fintype.equivFinOfCardEq (codeNumber (ι:=ι) n)).symm
  exact ⟨e.toEmbedding.trans g,fun i => ⟨e i,hg _⟩,fun i j => ho (e i) (e j)⟩

theorem sevenTies (G : Game (Fin 3) 6) :
    ∃ f : Fin 139968 ↪ Cube 14,
      (∀ i, ∃ p, Wins G p (f i)) ∧ ∀ i j, f i ≠ -f j := by
  have h := manyTies G
  rw [Fintype.card_fin] at h
  exact h

end OddCube
