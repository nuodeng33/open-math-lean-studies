import RailExchange
import RailCopies

namespace QuiverTransport
open Module Finset
noncomputable section

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
variable {J : Type*} {A : V →ₗ[K] W} {B : (J → V) →ₗ[K] (J → W)}
  {S : Submodule K (J → V)} {T : Submodule K (J → W)}

def Reflects (A : V →ₗ[K] W) (B : (J → V) →ₗ[K] (J → W)) :=
  ∀ Z : Submodule K W, (copies J Z).comap B = copies J (Z.comap A)

theorem lift_map (h : Reflects A B) {U : Submodule K V} {Z : Submodule K W}
    (hu : U.map A ≤ Z) : (copies J U).map B ≤ copies J Z := by
  rw [Submodule.map_le_iff_le_comap, h]
  exact copies_mono (Submodule.map_le_iff_le_comap.mp hu)

variable [Fintype J] [FiniteDimensional K V] [FiniteDimensional K W]

theorem measured_exchange (h : Reflects A B) (hST : S.map B ≤ T) :
    Exchange A (countAt S) (countAt T) := by
  intro U Z
  let X := S ⊓ copies J U
  let Y := T ⊓ copies J Z
  have hm : X.map B ≤ T := (Submodule.map_mono inf_le_left).trans hST
  have hin : X ⊓ Y.comap B ≤ S ⊓ copies J (U ⊓ Z.comap A) := by
    unfold Y X
    rw [Submodule.comap_inf,h,copies_inf]
    exact le_inf (inf_le_left.trans inf_le_left)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
  have hout : Y ⊔ X.map B ≤ T ⊓ copies J (Z ⊔ U.map A) := by
    have hba : (copies J U).map B ≤ copies J (Z ⊔ U.map A) := lift_map h le_sup_right
    exact sup_le (inf_le_inf_left _ (copies_mono le_sup_left))
      (le_inf hm ((Submodule.map_mono inf_le_right).trans hba))
  exact (exchange_rank X B Y).symm.le.trans
    (add_le_add (Submodule.finrank_mono hin) (Submodule.finrank_mono hout))

theorem measured_id : Exchange (LinearMap.id : V →ₗ[K] V) (countAt S) (countAt S) := by
  have hi : Reflects (LinearMap.id : V →ₗ[K] V)
      (LinearMap.id : (J → V) →ₗ[K] (J → V)) := by
    intro Z
    simp
  exact measured_exchange hi (by simp)

end
end QuiverTransport
