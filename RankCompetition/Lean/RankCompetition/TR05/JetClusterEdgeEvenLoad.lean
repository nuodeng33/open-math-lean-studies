module

public import RankCompetition.TR05.JetClusterEdgeEvenData

/-!
Only the extra pairs enter row zero. Beyond the alternating interval
the main secondary destinations identify their sources uniquely.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.EdgeEven.Limits
open Batches

variable {A q s : ℕ} (H : Limits A q s)

def free (s : ℕ) (i : Fin A) (v : ℕ) := if 0 < i.val ∧ i.val ≤ 2*s then 0 else v

theorem load (i : Fin A) (v : ℕ → ℕ) (L : ℕ)
    (hr : s * v 2 ≤ L) (hb : ∀ j : Fin A, pairs q s j * v 2 + triples q s j * v 3 ≤ L) :
    toRow H.data i (fun z => v z.n) ≤ free s i L := by
  rw [H.received]
  by_cases hi : i.val ≤ 2*s
  · have he : (∑ j, if H.target j = i then pairs q s j * v 2 + triples q s j * v 3 else 0) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      by_cases hj : j.val < 2*s
      · have hji : H.target j ≠ i := by
          intro h
          have h' := congrArg Fin.val h
          simp only [target,ite_eq_left hj] at h'
          omega
        rw [ite_eq_right hji]
      simp [pairs,triples,bulk,hj]
    rw [he,add_zero]
    by_cases hi' : H.root = i
    · subst i
      simpa [free,root] using hr
    simp [hi']
  have h₀ : H.root ≠ i := by
    intro h
    have he : 0 = i.val := congrArg Fin.val h
    omega
  let k : Fin A := ⟨i.val-(2*s+1),by omega⟩
  rw [ite_eq_right h₀,zero_add,sum_eq_single_of_mem k (mem_univ _)]
  · unfold free
    rw [ite_eq_right (show ¬(0 < i.val ∧ i.val ≤ 2*s) from fun h => hi h.2)]
    split
    · exact hb k
    exact Nat.zero_le _
  intro j _ hj
  have hji : H.target j ≠ i := by
    intro h
    have he := congrArg Fin.val h
    apply hj
    apply Fin.ext
    dsimp only [target] at he
    dsimp only [k]
    split at he <;> omega
  rw [ite_eq_right hji]

theorem bounds (i : Fin A) :
    toRow H.data i Batch.n ≤ free s i q ∧
    toRow H.data i (fun z => (z.n-1)^2) ≤ free s i (q-s) := by
  have := H.gap
  have := H.wide
  constructor
  · apply H.load i id
    · simp only [id_eq]
      omega
    intro j
    obtain ⟨he,_,hw,_⟩ := H.split j
    simp only [id_eq]
    omega
  apply H.load i (fun k => (k-1)^2)
  · simp
    omega
  intro j
  have hc := (H.split j).2.2.2.1
  unfold cost at hc
  simp
  omega

end RankCompetition.TR05.Jet.Cluster.EdgeEven.Limits
