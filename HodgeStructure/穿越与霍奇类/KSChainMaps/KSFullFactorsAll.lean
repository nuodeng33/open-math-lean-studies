import KSFullFactorsAction

namespace KSFactors
open KSUnary KSKoszul KSOperator
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
open KSBar (augmentation)
open KSAction (slide)
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

theorem augmentationSlide (a : Δ) (f : M →+ N) (x : KSBar.Group M) :
    augmentation (slide a f x) = f (augmentation x) := by
  have e : augmentation.comp (slide a f) = f.comp augmentation := by
    apply KSBar.determine
    intro p s v
    rw [AddMonoidHom.comp_apply,KSAction.onAtom,KSBar.augment,
      AddMonoidHom.comp_apply,KSBar.augment]
    split
    · rfl
    exact (map_zero _).symm
  exact DFunLike.congr_fun e x

def resolution (A : KSBar.Complex M) :=
  (∀ x, A.D (A.D x)=0) ∧ (∀ x, augmentation (A.D x)=A.d (augmentation x)) ∧
  (∀ x, A.D (A.cone x)+A.cone (A.D x)=x-KSBar.unit (augmentation x)) ∧
  (∀ x, A.D x = 0 → ((∃ y, A.D y = x) ↔ ∃ t, A.d t = augmentation x)) ∧
  (∀ t, A.d t=0 → ∃ x, A.D x=0 ∧ augmentation x=t)

theorem resolved (A : KSBar.Complex M) : resolution A :=
  ⟨A.squareD,A.commute,A.contraction,A.comparison,A.lifts⟩

def verified (B : KSReceipt.Tables) :=
  KSJoin.compares B ∧ ∀ j, equivariant (B j)

/-- The two actual tables, their one-step maps and two-step homotopies
on translated sheets, together with the free resolution identities. -/
theorem all :
    (∃ B : KSReceipt.Tables, verified B) ∧
    (∀ B : KSReceipt.Tables, verified B) ∧
    (∀ {P : Type} [AddCommGroup P] (A : KSBar.Complex P), resolution A) ∧
    (∀ {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
        (a : Δ) (f : P →+ Q) (A : KSBar.Complex P) (B : KSBar.Complex Q),
        KSAction.compatible f A B →
        (∀ x, slide a f (A.D x)=B.D (slide a f x)) ∧
        (∀ x, augmentation (slide a f x)=f (augmentation x))) := by
  obtain ⟨B,h⟩ := KSJoin.all.1
  refine ⟨⟨B,h,fun j => active (B j)⟩,
    fun P => ⟨KSJoin.certified P,fun j => active (P j)⟩,?_,?_⟩
  · intros
    exact resolved _
  intro P Q _ _ a f A C g
  exact ⟨KSAction.chain a f A C g,augmentationSlide a f⟩

end
end KSFactors