module

public import RankCompetition.TR05.JetPlaneExterior

/-!
The available external positions include every unused cell and paired cells on both strips.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Plane
open RankCompetition.TR05.Group
variable {A B C I L J D : Type}

theorem count_unused [Fintype A] [Fintype I] (e : I ↪ A) :
    Fintype.card {x // ∀ i, x ≠ e i} = Fintype.card A - Fintype.card I := by
  let H := Set.range e
  have h : Fintype.card H = Fintype.card I :=
    (Fintype.card_congr (Equiv.ofInjective e e.injective)).symm
  let v : {x // ∀ i, x ≠ e i} ≃ {x // ¬ x ∈ H} := Equiv.subtypeEquivRight (by
    intro x
    simp only [H,Set.mem_range,not_exists,Ne,eq_comm])
  rw [Fintype.card_congr v,Fintype.card_subtype_compl]
  exact congrArg (fun t => Fintype.card A - t) h

theorem available [Fintype A] [Fintype B] [Fintype I] [Fintype L] (G : Coordinates A B I)
    (P : Type) [Fintype P]
    (h : Fintype.card L ≤
      (Fintype.card A - Fintype.card I)*(Fintype.card B - Fintype.card I) +
      Fintype.card P*((Fintype.card A - Fintype.card I)+(Fintype.card B - Fintype.card I))) :
    Nonempty (L ↪ G.Avail P) := by
  apply Function.Embedding.nonempty_of_card_le
  have hx : Fintype.card {x // G.vacantX x} = Fintype.card A - Fintype.card I := by
    apply Eq.trans _ (count_unused G.x)
    exact Fintype.card_congr (Equiv.refl _)
  have hy : Fintype.card {y // G.vacantY y} = Fintype.card B - Fintype.card I := by
    apply Eq.trans _ (count_unused G.y)
    exact Fintype.card_congr (Equiv.refl _)
  simp only [Coordinates.Avail,Fintype.card_sum,Fintype.card_prod,hx,hy]
  rw [mul_comm (Fintype.card A - Fintype.card I) (Fintype.card P),← mul_add,
    add_comm (Fintype.card B - Fintype.card I)]
  exact h

variable {a b t : ℕ}
theorem choose_coordinates (ha : t ≤ a) (hb : t ≤ b) :
    Nonempty (Coordinates (Fin a) (Fin b) (Fin t)) :=
  ⟨⟨Fin.castLEEmb ha, Fin.castLEEmb hb, ⟨fun i => (i.val : ℝ),
    fun i j he => Fin.ext (by change (i.val : ℝ) = j.val at he;exact_mod_cast he)⟩⟩⟩

end Plane

end RankCompetition.TR05.Jet
