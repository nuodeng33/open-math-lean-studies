module

public import RankCompetition.TR05.MixedBasis
public import RankCompetition.TR05.MixedSymmetry
public import RankCompetition.TR05.MixedReduce
public import RankCompetition.TR05.ManyIndependent

/-!
For the family of mixed pairs, proper generic spans have no common
nonzero vector. The strict rank increment bound therefore applies.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group.Mixed

open RankCompetition.TR05.Group.Growth RankCompetition.TR05.Group.Block
variable {d k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

variable (p : Full n)

theorem no_common (h : total (model p (S:=S)) k < finrank ℝ (Cell n S → ℝ)) :
    NoCommon (model p (S:=S)) k := by
  intro v hv
  by_contra hn
  rw [finrank_pi] at h
  have hw : v ∈ common wide k := by
    exact hv.mono fun x hx => by rw [ranges p]; exact hx
  refine common_small (wide (n:=n) (S:=S)) (n:=k) ?_ ?_
  · intro x
    rw [ranges p]
    exact lt_of_le_of_lt (total_upper (model p) k x) h
  intro q
  have e : (fun a b : Cell n S => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Cell n S)) := Subsingleton.elim _ _
  rw [e]
  exact full hw hn q

theorem all_nonzero :
    General (fun x : Fin k → Input n S => ∀ i, Nonvanishing (x i).1) := by
  let L : (Fin k → Input n S) →ₗ[ℝ] (Fin k → Raw n S) :=
    { toFun := fun z i => (z i).1, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  exact general_nonzero.lift (PMap.linear L) (fun y => ⟨fun i => (y i,0),rfl⟩)

theorem many (hn : ∀ i, 2 ≤ n i) (hd : 3 ≤ S.card)
    (hs : (k-1 + Height p S)*(2*Height p S+1) < Fintype.card (Cell n S)) :
    ∃ z : Fin k → Input n S, (∀ i, Nonvanishing (z i).1) ∧
      Function.Injective (assemble (model p) z) := by
  have hq : finrank ℝ (Core p S) = 2*Height p S+1 := by
    simp only [Core,TangentData,finrank_prod,finrank_self,finrank_pi,Height]
    omega
  refine (all_nonzero.and (many_independent (model p) (model_poly p)
    (seed_injective p hn hd) (fun _ h => no_common p h) ?_)).some
  rw [hq,finrank_pi,Nat.add_sub_cancel]
  rw [Nat.add_mul] at hs
  rw [Nat.mul_assoc]
  omega

end RankCompetition.TR05.Group.Mixed
