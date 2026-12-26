module

public import RankCompetition.TR05.BundleMasks
public import RankCompetition.TR05.Slots

/-!
Merge selected groups of factors by adding their numbers of free
coordinates. In each retained output row at most one factor in any
given group moves. The mixed test then transfers to the original chart.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Bundles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence RankCompetition.TR05.Confluence.Band

variable {d h k : ℕ} {n : Fin d → ℕ} {m : Fin h → ℕ}
  {S : Finset (Fin d)} {T : Finset (Fin h)} (p : Full n) (q : Full m)

def sizeAt (n : Fin d → ℕ) {S : Finset (Fin d)} (g : S → T) (j : T) :=
  ∑ i ∈ univ.filter (fun i => g i = j), (n i - 1)

theorem width (g : S → T) (j : T) :
    Fintype.card {x : Coord p S // g x.1 = j} = sizeAt n g j := by
  rw [Fintype.card_subtype,sizeAt,card_eq_sum_ones,sum_filter,sum_filter]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : g i = j
  · simp [hi,Fintype.card_subtype_compl]
  simp [hi]

theorem arrange (g : S → T) (hw : ∀ j, sizeAt n g j = m j - 1) :
    ∃ e : Coord q T ≃ Coord p S, ∀ a, g (e a).1 = a.1 := by
  let f (u : Coord p S) := g u.1
  have he (i : T) :
      Fintype.card {j : Fin (m i) // j ≠ q i} = Fintype.card {u // f u = i} := by
    change _ = Fintype.card {u : Coord p S // g u.1 = i}
    rw [width p g,hw]
    simp [Fintype.card_subtype_compl]
  let a (i : T) := Fintype.equivOfCardEq (he i)
  refine ⟨(Equiv.sigmaCongrRight a).trans (Equiv.sigmaFiberEquiv f),?_⟩
  intro u
  exact (a _ u.2).property

theorem group_fit (g : S → T) (hw : ∀ j, sizeAt n g j = m j - 1)
    (hf : Fits (chart q T) k) : Fits (chart p S) k := by
  obtain ⟨e,he⟩ := arrange p q g hw
  refine transport e (fun x => ?_) hf
  apply Radix.cell
  intro u hu v hv huv
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hv
  have hf : a.1 = b.1 := (he a).symm.trans ((congrArg g huv).trans (he b))
  exact congrArg e ((Block.bij q T x).2.1 ha hb hf)

end RankCompetition.TR05.Bundles
