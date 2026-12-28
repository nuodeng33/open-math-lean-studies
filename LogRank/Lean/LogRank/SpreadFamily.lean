module

public import LogRank.SpreadCompatible

/-! The monograph's finite covering theorem for menus of compatible input classes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]

open Matrix Module LogRankConjecture ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y]
open StructureCompetition Angle

abbrev Legal (R : X → X → Prop) :=
  {s : Finset X // ∀ x ∈ s, ∀ y ∈ s, R x y}

instance legal_nonempty (R : X → X → Prop) : Nonempty (Legal R) :=
  ⟨⟨∅,fun x hx => ((notMem_empty x) hx).elim⟩⟩

def menu (R : X → X → Prop) (i : Legal R) : Set ℝ := goals i.val

def error (R : X → X → Prop) (k : ℕ) := W (menu R) (goals (univ : Finset X)) k

variable {R : X → X → Prop} {k : ℕ}

theorem present (i : Legal R) (x : X) (hx : x ∈ i.val) :
    strategyErr (menu R) i (tagRow x) = 0 := by
  rw [strategyErr_eq_infDist_S]
  exact Metric.infDist_zero_of_mem (Set.mem_insert_of_mem _ ⟨x,hx,rfl⟩)

theorem absent (i : Legal R) (x : X) (hx : x ∉ i.val) :
    1 ≤ strategyErr (menu R) i (tagRow x) := by
  have h : (menu R i).Nonempty := ⟨0,Set.mem_insert _ _⟩
  rw [strategyErr_eq_infDist_S,Metric.le_infDist h]
  rintro z (rfl | ⟨y,hy,rfl⟩)
  · rw [Real.dist_eq,sub_zero]
    exact (cellCode_pos _).trans (le_abs_self _)
  exact cellCode_sep (fun e => hx ((show x = y from congrArg Prod.fst e).symm ▸ hy))

theorem decode (hk : 0 < k) (he : error R k < 1) :
    ∃ p : X → Fin k, Fits R p := by
  have hn : (goals (univ : Finset X)).Nonempty := ⟨0,Set.mem_insert _ _⟩
  obtain ⟨T,ht,hc,hu⟩ :=
    (W_le_iff_closed_nbhd_cover (menu R) (goals_compact univ) hn hk (error R k)).mp le_rfl
  have h (x : X) : ∃ a : ↥T, x ∈ a.val.val := by
    have hd : tagRow x ∈ goals (univ : Finset X) :=
      Set.mem_insert_of_mem _ ⟨x,mem_univ _,rfl⟩
    obtain ⟨i,hi,hv⟩ := Set.mem_iUnion₂.mp (hu hd)
    exact ⟨⟨i,hi⟩,Classical.byContradiction fun hx => he.not_ge ((absent i x hx).trans hv)⟩
  choose g hg using h
  let e := T.equivFin.toEmbedding.trans (Fin.castLEEmb hc)
  refine ⟨fun x => e (g x),?_⟩
  intro x y hxy
  have h' : g x = g y := e.injective hxy
  exact (g x).val.property x (hg x) y (by rw [h']; exact hg y)

end LogRank.Spread
