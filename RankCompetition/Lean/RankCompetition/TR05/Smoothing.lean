module

public import RankCompetition.TR05.Absorption
public import RankCompetition.TR05.FreedColumn
public import RankCompetition.TR05.LiftLimit
public import RankCompetition.TR05.ShrinkPair

/-!
Opening one of several simultaneous collisions. Iterate to reach
a single mixed pair and otherwise separated ordinary tangents.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

variable (C : Chart K Q)
variable {P Y : Type} [Fintype P] [Fintype Y] [DecidableEq P]
variable [Fintype K] [Fintype Q] {S : Finset P} {i : P} {z : Nodes P Y K}

theorem carry (S : Finset P) (i : P) (z : Nodes P Y K) {u : Q → ℝ}
    (hu : u ∈ attainable (ordinary C (z.1 i).1 (z.1 i).2)) :
    (u,0) ∈ attainable (opening C S i z) := by
  obtain ⟨c,hc,hr⟩ := hu
  refine ⟨fun t => (c t,0),hc.prodMk_nhds tendsto_const_nhds,?_⟩
  filter_upwards [hr] with t ht
  obtain ⟨v,hv⟩ := ht
  rw [← hv]
  exact local_pair C S i z t v

theorem restored (hi : i ∈ S) (z : Nodes P Y K) (u : Weights P Y K) :
    restore C S i z u ∈ attainable (opening C S i z) := by
  have h := steady (fun t => other_columns C hi z t u)
  have he := carry C S i z
    (doublet_attainable C (z.1 i).1 (z.1 i).2 (u.1 i))
  have hf := carry C S i z (cubic_attainable C (z.1 i).1 (z.1 i).2)
  have ht := Submodule.add_mem _ (Submodule.add_mem _ h he)
    (Submodule.smul_mem _ (u.1 i).2.1 hf)
  rw [restore_apply]
  convert ht using 1
  ext <;> simp

theorem peel {a : Nodes P Y K} (hs : S.Nonempty)
    (ha : Function.Injective (columns C ∅ a)) (hz : Good C S z) :
    ∃ i ∈ S, ∃ b : Nodes P Y K, Good C (S.erase i) b := by
  obtain ⟨b,hb,i,hi,hc⟩ := escape C hs ha hz
  obtain ⟨t,ht⟩ := (via_limits (restore_injective C hb hc) (restored C hi b)).exists
  exact ⟨i,hi,scaled i b t,ht⟩

theorem one_pair {a : Nodes P Y K} (hs : S.Nonempty)
    (ha : Function.Injective (columns C ∅ a)) (hz : Good C S z) :
    ∃ i ∈ S, ∃ b : Nodes P Y K, Good C {i} b := by
  induction S using Finset.strongInductionOn generalizing z with
  | _ S ih =>
    obtain ⟨j,hj,y,hy⟩ := peel C hs ha hz
    rcases (S.erase j).eq_empty_or_nonempty with h|h
    · have eq : S = {j} := by simpa [h] using (insert_erase hj).symm
      exact ⟨j,hj,z,eq ▸ hz⟩
    obtain ⟨i,hi,b,hb⟩ := ih _ (erase_ssubset hj) h hy
    exact ⟨i,mem_of_mem_erase hi,b,hb⟩

end RankCompetition.TR05.Confluence
