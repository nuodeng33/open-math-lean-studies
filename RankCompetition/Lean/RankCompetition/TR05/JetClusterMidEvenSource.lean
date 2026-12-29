module

public import RankCompetition.TR05.JetClusterMidEvenBatches

/-! The low, high, and remaining rows have the prescribed total sizes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidEven
open Batches
namespace Model

variable {A q s k : ℕ} (G : Model A q s k)

theorem cases (r : Fin A) :
    (∃ i, r = G.low i) ∨ (∃ i, r = G.high i) ∨ (∃ j, r = G.rest j) := by
  by_cases h : r.val < s
  · exact Or.inl ⟨⟨r.val,h⟩,rfl⟩
  by_cases h' : r.val < 2*s
  · exact Or.inr (Or.inl ⟨⟨r.val-s,by omega⟩,Fin.ext (by dsimp only [high];omega)⟩)
  exact Or.inr (Or.inr ⟨⟨r.val-2*s,by omega⟩,Fin.ext (by dsimp only [rest];omega)⟩)

theorem from_low (i : Fin s) (v : ℕ → ℕ) :
    fromRow G.batches (G.low i) (fun z => v z.n) = G.lowCost v := by
  have hl (j : Fin s) : G.low j = G.low i ↔ j=i := by simp [low,Fin.ext_iff]
  have hh (j : Fin s) : G.high j ≠ G.low i := by simp only [ne_eq,Fin.ext_iff,high,low];omega
  have hr (j : Fin (A-2*s)) : G.rest j ≠ G.low i := by simp only [ne_eq,Fin.ext_iff,rest,low];omega
  simp [G.outgoing,hl,hh,hr]

theorem from_high (i : Fin s) (v : ℕ → ℕ) :
    fromRow G.batches (G.high i) (fun z => v z.n) = G.highCost v := by
  have hl (j : Fin s) : G.low j ≠ G.high i := by simp only [ne_eq,Fin.ext_iff,high,low];omega
  have hh (j : Fin s) : G.high j = G.high i ↔ j=i := by simp [high,Fin.ext_iff]
  have hr (j : Fin (A-2*s)) : G.rest j ≠ G.high i := by simp only [ne_eq,Fin.ext_iff,rest,high];omega
  simp [G.outgoing,hl,hh,hr]

theorem from_rest (i : Fin (A-2*s)) (v : ℕ → ℕ) :
    fromRow G.batches (G.rest i) (fun z => v z.n) = G.baseCost i v := by
  have hl (j : Fin s) : G.low j ≠ G.rest i := by simp only [ne_eq,Fin.ext_iff,rest,low];omega
  have hh (j : Fin s) : G.high j ≠ G.rest i := by simp only [ne_eq,Fin.ext_iff,rest,high];omega
  have hr (j : Fin (A-2*s)) : G.rest j = G.rest i ↔ j=i := by simp [rest,Fin.ext_iff]
  simp [G.outgoing,hl,hh,hr]

theorem push_le (i : Fin (A-2*s)) : 2*G.push i ≤ q := by
  unfold push
  split
  · exact G.p.inside
  omega

theorem source (r : Fin A) : fromRow G.batches r Batch.n = size q s r := by
  change fromRow G.batches r (fun z => id z.n) = _
  rcases G.cases r with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · rw [G.from_low,show size q s (G.low i)=q by dsimp only [size,low];split <;> omega]
    exact G.p.mass
  · rw [G.from_high,show size q s (G.high i)=q+1 by dsimp only [size,high];split <;> omega]
    have hp := G.p.part
    have hm := G.b.mass
    simp only [highCost,id_eq,← sum_mul]
    omega
  rw [G.from_rest,show size q s (G.rest i)=q by dsimp only [size,rest];split <;> omega]
  have := G.push_le i
  simp only [baseCost,id_eq,mul_one]
  omega

end Model

end RankCompetition.TR05.Jet.Cluster.MidEven
