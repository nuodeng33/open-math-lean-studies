module

public import LogRank.BlendFactors

/-! A local price hypothesis inherited by taking subtables. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Willow

open Finset Blend
open scoped Classical
variable {X Y : Type} {f : X → Y → Bool} {A : ℝ}

/-- Each nonempty subtable admits a bounded factorization on at least half
of the rows and at least half of the columns. -/
def Affordable (f : X → Y → Bool) (A : ℝ) : Prop :=
  ∀ (S : Finset X) (T : Finset Y), S.Nonempty → T.Nonempty →
    ∃ U ⊆ S, ∃ V ⊆ T, S.card ≤ 2*U.card ∧ T.card ≤ 2*V.card ∧
      Price (Paths.signed (fun i : ↥U => fun j : ↥V => f i.val j.val)) A

theorem affordable (h : Price (Paths.signed f) A) : Affordable f A := by
  obtain ⟨H,inst,l,w,hl,hw,ht⟩ := h
  intro S T _ _
  exact ⟨S,Subset.rfl,T,Subset.rfl,by omega,by omega,H,inst,
    fun i => l i.val,fun j => w j.val,fun i => hl i.val,fun j => hw j.val,
    fun i j => ht i.val j.val⟩

end LogRank.Willow
