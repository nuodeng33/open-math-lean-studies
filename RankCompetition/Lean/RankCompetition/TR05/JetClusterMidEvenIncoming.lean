module

public import RankCompetition.TR05.JetClusterMidEvenBatches

/-! Separate incoming contributions by private, shared and low destinations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidEven
open Batches
namespace Model

variable {A q s k : ℕ} (G : Model A q s k)

def requests (i : Fin A) (v : ℕ → ℕ) :=
  ∑ p : Fin s × Fin k, if G.slot p.1 p.2 = i then G.cost p.2 v else 0

def joint (i : Fin A) (v : ℕ → ℕ) :=
  ∑ l : Fin s, if G.shared l = i then (G.p.z+G.p.e)*v 3 else 0

def direct (i : Fin A) (v : ℕ → ℕ) :=
  ∑ l : Fin s, if G.low l = i then G.b.a*v 2+G.b.b*v 3 else 0

def recycled (i : Fin A) (v : ℕ → ℕ) :=
  ∑ j : Fin (A-2*s), if G.extra j = i then G.push j*v 2 else 0

theorem incoming (r : Fin A) (v : ℕ → ℕ) :
    toRow G.batches r (fun z => v z.n) =
      G.requests r v + (G.joint r v + G.direct r v) + G.recycled r v := by
  rw [toRow,Fintype.sum_sum_type,Fintype.sum_sum_type,← add_assoc]
  simp only [Fintype.sum_prod_type,requests,joint,direct,recycled]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hm := G.p.low
    by_cases h : G.slot i j = r <;>
      simp [batches,ordinary,Fin.sum_univ_succ,h,cost,
        show 1<G.p.m by omega,show 0<G.p.m by omega,add_assoc]
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hh : G.shared i = r <;> by_cases hl : G.low i = r <;>
      simp [batches,other,Fin.sum_univ_succ,hh,hl,add_mul,add_assoc]
  refine sum_congr rfl fun j _ => ?_
  simp [batches,base,Fin.sum_univ_succ]

end Model

end RankCompetition.TR05.Jet.Cluster.MidEven
