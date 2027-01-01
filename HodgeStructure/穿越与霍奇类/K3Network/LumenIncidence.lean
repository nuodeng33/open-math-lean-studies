import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Rat.Cast.CharZero

set_option maxHeartbeats 650000
namespace KSLumen

open Module
noncomputable section
variable {B J E V : Type} [AddCommGroup B] [Module ℚ B]
   [Fintype J] [Fintype E] [Fintype V]

def FreeSum (b : J → B) : Prop :=
  ∀ (c : J → ℚ), (∑ i, c i • b i) = 0 → ∀ i j, c i = c j

def lift (v : B) : ℚ × B := (1, v)

theorem lifted {b : J → B} (h : FreeSum b) :
    LinearIndependent ℚ (fun j => lift (b j)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hb : (∑ j, c j • b j) = 0 := by
    simpa [lift, Prod.snd_sum] using congrArg Prod.snd hc
  have hs : (∑ j, c j) = 0 := by
    simpa [lift, Prod.fst_sum] using congrArg Prod.fst hc
  have hn : (Fintype.card J : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have he : c = fun _ => c i := funext fun j => h c hb j i
  rw [he] at hs
  simpa [hn] using hs

theorem rows {b : E × Bool → B} (h : FreeSum b) :
    LinearIndependent ℚ (fun i => lift (b (i,false)) + lift (b (i,true))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hs : (∑ j : E × Bool, c j.1 • lift (b j)) = 0 := by
    rw [Fintype.sum_prod_type]
    simpa [Fintype.sum_bool, smul_add, add_comm] using hc
  exact Fintype.linearIndependent_iff.mp (lifted h) (fun j => c j.1) hs (i,false)

theorem incidence {b : E × Bool → B} (h : FreeSum b)
    (cent : V → B) (ends : E × Bool → V)
    (hpair : ∀ i, b (i,false) + b (i,true) =
        cent (ends (i,false)) + cent (ends (i,true))) :
    Fintype.card E ≤ Fintype.card V := by
  let C := Submodule.span ℚ (Set.range fun k => lift (cent k))
  let S := Submodule.span ℚ (Set.range fun i => lift (b (i,false)) + lift (b (i,true)))
  have hs : S ≤ C := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have ht : lift (b (i,false)) + lift (b (i,true)) =
        lift (cent (ends (i,false))) + lift (cent (ends (i,true))) := by
      exact Prod.ext rfl (hpair i)
    change lift (b (i,false)) + lift (b (i,true)) ∈ C
    rw [ht]
    exact C.add_mem (Submodule.subset_span ⟨_,rfl⟩) (Submodule.subset_span ⟨_,rfl⟩)
  rw [← finrank_span_eq_card (rows h)]
  let _ : Module.Finite ℚ C := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  exact le_trans (Submodule.finrank_mono hs) (finrank_range_le_card (R := ℚ) (fun k => lift (cent k)))

end

end KSLumen