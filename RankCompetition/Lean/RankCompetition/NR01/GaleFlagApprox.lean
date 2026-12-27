module

public import RankCompetition.NR01.GaleFlagPositive

/-!
# A common perturbation for two families of lifts
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

variable {V W : Submodule ℝ E} {S : Finset (Fin 9)} {A B : E ≃ₗ[ℝ] E}

namespace Perturbation

variable (P : Perturbation V W)

def tail (k : ℕ) : Perturbation V W where
  A n := P.A (n+k)
  B n := P.B (n+k)
  pair n := P.pair (n+k)
  tendA x := (P.tendA x).comp (tendsto_add_atTop_nat k)
  tendB y := (P.tendB y).comp (tendsto_add_atTop_nat k)
  left n := P.left (n+k)
  right n := P.right (n+k)
  flag n := P.flag (n+k)

theorem positive_tail {u w : E} (hu : Positive u) (hw : Positive w) :
    ∃ k, (∀ n, Positive ((P.tail k).A n u)) ∧ (∀ n, Positive ((P.tail k).B n w)) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1
    ((eventually_pos (P.tendA u) hu).and (eventually_pos (P.tendB w) hw))
  exact ⟨k,fun n => (hk (n+k) (by omega)).1,fun n => (hk (n+k) (by omega)).2⟩

theorem approx {ι κ : Type*} {u w : E} (hu : u ∈ V) (hpu : Positive u)
    (hw : w ∈ W) (hpw : Positive w)
    (x : ι → E) (y : κ → E) (hx : ∀ i, x i ∈ V) (hx' : ∀ i k, 0 ≤ x i k)
    (hy : ∀ j, y j ∈ W) (hy' : ∀ j k, 0 ≤ y j k) :
    ∃ k, ∃ X : ℕ → ι → E, ∃ Y : ℕ → κ → E,
      (∀ n i, X n i ∈ V.map ((P.tail k).A n).toLinearMap ∧ Positive (X n i)) ∧
      (∀ n j, Y n j ∈ W.map ((P.tail k).B n).toLinearMap ∧ Positive (Y n j)) ∧
      (∀ i, Tendsto (fun n => X n i) atTop (𝓝 (x i))) ∧
      (∀ j, Tendsto (fun n => Y n j) atTop (𝓝 (y j))) := by
  obtain ⟨k,hA,hB⟩ := P.positive_tail hpu hpw
  choose X hX htX using fun i => approx_one (P.tail k).tendA hu hpu hA (hx i) (hx' i)
  choose Y hY htY using fun j => approx_one (P.tail k).tendB hw hpw hB (hy j) (hy' j)
  exact ⟨k,fun n i => X i n,fun n j => Y j n,fun n i => hX i n,fun n j => hY j n,htX,htY⟩

end Perturbation


end RankCompetition.NR01.Gale.Flag
