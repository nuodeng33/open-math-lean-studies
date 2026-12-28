module

public import LogRank.SquareSlotRoute

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix

variable {I A K L : Type}

/-- Symmetry in the full set of positions. -/
def Invariant (U : (A → I) → ℝ) : Prop :=
  ∀ (x : A → I) (σ : Perm A), U (x ∘ σ) = U x

def blend (e : K ⊕ L ≃ A) : ((K → I) × (L → I)) ≃ (A → I) :=
  (Equiv.sumArrowEquivProdArrow K L I).symm.trans (e.arrowCongr (Equiv.refl I))

@[simp] theorem blend_left (e : K ⊕ L ≃ A) (a : K → I) (b : L → I) (k : K) :
    blend e (a,b) (e (.inl k)) = a k := by
  change Sum.elim a b (e.symm (e (.inl k))) = _
  rw [symm_apply_apply]
  rfl

@[simp] theorem blend_right (e : K ⊕ L ≃ A) (a : K → I) (b : L → I) (l : L) :
    blend e (a,b) (e (.inr l)) = b l := by
  change Sum.elim a b (e.symm (e (.inr l))) = _
  rw [symm_apply_apply]
  rfl

theorem Invariant.reindex {U : (A → I) → ℝ} (hU : Invariant U)
    (e f : K ⊕ L ≃ A) (x : A → I) (a : K → I) (b : L → I)
    (hl : ∀ k, x (f (.inl k)) = a k) (hr : ∀ l, x (f (.inr l)) = b l) :
    U x = U (blend e (a,b)) := by
  rw [← hU x (e.symm.trans f)]
  apply congrArg U
  funext i
  obtain ⟨k,rfl⟩ := e.surjective i
  cases k with
  | inl k => simp [hl]
  | inr l => simp [hr]

/-- Display the four blocks of a word after the two independent changes of indices. -/
def pack (e f : K ⊕ L ≃ A) :
    (((K → I) × (L → I)) × ((K → I) × (L → I))) ≃ (A ⊕ A → I) :=
  ((blend e).prodCongr (blend f)).trans (Equiv.sumArrowEquivProdArrow A A I).symm

@[simp] theorem pack_left (e f : K ⊕ L ≃ A) (a c : K → I) (b d : L → I) (i : A) :
    pack e f ((a,b),(c,d)) (.inl i) = blend e (a,b) i := rfl

@[simp] theorem pack_right (e f : K ⊕ L ≃ A) (a c : K → I) (b d : L → I) (i : A) :
    pack e f ((a,b),(c,d)) (.inr i) = blend f (c,d) i := rfl

def splitProduct (U : (A → I) → ℝ) (x : A ⊕ A → I) : ℝ :=
  U (x ∘ Sum.inl) * U (x ∘ Sum.inr)

theorem pair_pack {U : (A → I) → ℝ} (hU : Invariant U)
    (σ : Perm (A ⊕ A)) (e f p q : K ⊕ L ≃ A)
    (h₁ : ∀ k, σ (.inl (p (.inl k))) = .inl (e (.inl k)))
    (h₂ : ∀ l, σ (.inl (p (.inr l))) = .inr (f (.inr l)))
    (h₃ : ∀ k, σ (.inr (q (.inl k))) = .inr (f (.inl k)))
    (h₄ : ∀ l, σ (.inr (q (.inr l))) = .inl (e (.inr l)))
    (a c : K → I) (b d : L → I) :
    let x := pack e f ((a,b),(c,d))
    splitProduct U x * splitProduct U (x ∘ σ) =
      (U (blend e (a,b)) * U (blend e (c,d))) *
      (U (blend e (a,d)) * U (blend e (c,b))) := by
  dsimp only [splitProduct]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) (congrArg₂ (· * ·) ?_ ?_)
  · apply hU.reindex e f <;> intro <;> simp
  · apply hU.reindex e p <;> intro <;> simp [h₁,h₂]
  · apply hU.reindex e q <;> intro <;> simp [h₃,h₄]

end LogRank.Square
