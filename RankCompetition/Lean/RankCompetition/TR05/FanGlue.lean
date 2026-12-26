module

public import RankCompetition.TR05.FanPoly
public import RankCompetition.TR05.FanKernel

/-!
A cover by blocks of coefficient rows. The collision belongs to a
whole block, and every local test includes every radial slot. Each
test may use a different specialization of the entire tail.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

variable [Fintype I] (C : Chart K Q) (H : Labels I) (e : K)

def Possible (T : Finset I) (L : Type) :=
  ∃ (x : X I K) (g : Coeff L I), Localized T g ∧ Test C H e T x g

variable {C H e} {T : Finset I} {x : X I K}
  {D : J → Type} {U : J → Finset I}

theorem glue (hT : ∀ j, Balanced H (U j)) (hc : ∀ i, ∃ j, i ∈ U j)
    (g : ∀ j, Coeff (D j) I) (hg : ∀ j, Localized (U j) (g j))
    (ha : ∀ j, Test C H e (U j) x (g j)) :
    Test C H e univ x (fun w : Σ j,D j => g w.1 w.2) := by
  rw [test_iff]
  intro z u he _ hr
  have ht (j) := (ha j).restrict (hT j) (hg j) z (fun l => u ⟨j,l⟩)
    he (fun l => hr ⟨j,l⟩)
  constructor
  · funext i
    obtain ⟨j,hj⟩ := hc i
    exact (ht j).1 i hj
  exact funext fun t => congrFun (ht t.1).2 t.2

variable [Fintype J] [∀ j, Fintype (D j)] [Fintype K] [Fintype Q]

theorem collect (hT : ∀ j, Balanced H (U j)) (hc : ∀ i, ∃ j, i ∈ U j)
    (hp : ∀ j, Possible C H e (U j) (D j)) :
    Possible C H e univ (Σ j,D j) := by
  choose x g hg ht using hp
  obtain ⟨y,hy⟩ := (General.all univ (P:=fun j z => Test C H e (U j) z (g j))
    (fun j _ => (ht j).general)).some
  exact ⟨y,_,fun _ i hi => False.elim (hi (mem_univ _)),
    glue hT hc g hg (fun j => hy _ (mem_univ j))⟩

end RankCompetition.TR05.Fan
