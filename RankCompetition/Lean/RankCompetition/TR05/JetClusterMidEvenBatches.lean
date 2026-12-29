module

public import RankCompetition.TR05.JetClusterMidEvenLayout

/-! The batch labels and their source and destination weights. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidEven
open Batches
namespace Model

variable {A q s k : ℕ} (G : Model A q s k)

abbrev Labels (A s k : ℕ) :=
  ((Fin s × Fin k) × Fin 3) ⊕ (Fin s × Fin 4) ⊕ (Fin (A-2*s) × Fin 2)

def ordinary (i : Fin s) (j : Fin k) : Fin 3 → Batch (Fin A) :=
  ![⟨G.low i,G.slot i j,G.p.m,G.p.u j⟩,
    ⟨G.low i,G.slot i j,G.p.m+1,G.p.v j⟩,
    ⟨G.high i,G.slot i j,3,G.p.w j⟩]

def other (i : Fin s) : Fin 4 → Batch (Fin A) :=
  ![⟨G.low i,G.shared i,3,G.p.z⟩,⟨G.high i,G.shared i,3,G.p.e⟩,
    ⟨G.high i,G.low i,2,G.b.a⟩,⟨G.high i,G.low i,3,G.b.b⟩]

def base (j : Fin (A-2*s)) : Fin 2 → Batch (Fin A) :=
  ![⟨G.rest j,G.extra j,1,q-2*G.push j⟩,⟨G.rest j,G.extra j,2,G.push j⟩]

def batches : Labels A s k → Batch (Fin A)
  | .inl ((i,j),u) => G.ordinary i j u
  | .inr (.inl (i,u)) => G.other i u
  | .inr (.inr (j,u)) => G.base j u

def lowCost (v : ℕ → ℕ) :=
  (∑ j, (G.p.u j*v G.p.m + G.p.v j*v (G.p.m+1))) + G.p.z*v 3
def highCost (v : ℕ → ℕ) :=
  (∑ j, G.p.w j*v 3) + G.p.e*v 3 + G.b.a*v 2 + G.b.b*v 3
def baseCost (j : Fin (A-2*s)) (v : ℕ → ℕ) :=
  (q-2*G.push j)*v 1 + G.push j*v 2
def cost (j : Fin k) (v : ℕ → ℕ) :=
  G.p.u j*v G.p.m + G.p.v j*v (G.p.m+1) + G.p.w j*v 3

theorem outgoing (r : Fin A) (v : ℕ → ℕ) :
    fromRow G.batches r (fun z => v z.n) =
      (∑ i, if G.low i = r then G.lowCost v else 0) +
      (∑ i, if G.high i = r then G.highCost v else 0) +
      (∑ j, if G.rest j = r then G.baseCost j v else 0) := by
  rw [fromRow,Fintype.sum_sum_type,Fintype.sum_sum_type,← add_assoc]
  simp only [Fintype.sum_prod_type]
  apply congrArg₂ (· + ·)
  · rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [batches]
    by_cases hl : G.low i = r <;> by_cases hh : G.high i = r <;>
      simp [ordinary,other,Fin.sum_univ_succ,hl,hh,lowCost,highCost,sum_add_distrib] <;> omega
  refine sum_congr rfl fun j _ => ?_
  by_cases h : G.rest j = r <;> simp [batches,base,Fin.sum_univ_succ,h,baseCost]

end Model

end RankCompetition.TR05.Jet.Cluster.MidEven
