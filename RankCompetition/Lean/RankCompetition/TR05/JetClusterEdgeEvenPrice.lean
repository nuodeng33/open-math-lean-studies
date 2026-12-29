module

public import RankCompetition.TR05.JetClusterEdgeEvenLoad

/-! Check the three possible neighboring row sizes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.EdgeEven.Limits
open Batches

variable {A q s : ℕ} (H : Limits A q s)
include H

theorem area :
    (2*q-q)*(2*q+A-1-q)+q=q^2+A*q ∧
    (2*q-(q+1))*(2*q+A-1-(q+1))+3*q+A=q^2+A*q+2 := by
  have := H.rows
  have := H.wide
  obtain ⟨r,hr⟩ : ∃ r, q=r+1 := ⟨q-1,by omega⟩
  obtain ⟨m,hm⟩ : ∃ m, A=m+2 := ⟨A-2,by omega⟩
  rw [show 2*q-q=q by omega,show 2*q+A-1-q=q+m+1 by omega,
    show 2*q-(q+1)=r by omega,show 2*q+A-1-(q+1)=q+m by omega,hr,hm]
  constructor <;> ring

theorem limits (i : Fin A) :
    size q s i ≤ 2*q ∧ size q s i + size q s ((cycle A).symm i) ≤ 2*q+A-1 ∧
    toRow H.data i Batch.n ≤ 2*q-size q s i ∧
    A*q+s-size q s i + size q s ((cycle A).symm i)^2 +
      toRow H.data i (fun z => (z.n-1)^2) ≤
      (2*q-size q s i)*(2*q+A-1-size q s i) + squares q s ((cycle A).symm i) := by
  obtain ⟨j,rfl⟩ := (cycle A).surjective i
  rw [(cycle A).symm_apply_apply]
  have ha := H.rows
  have hq := H.wide
  have hs := H.rem
  have hg := H.gap
  have hq' : q ≤ A*q := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨hw,hd⟩ := H.bounds (cycle A j)
  obtain ⟨hp,hn,_,_,ht⟩ := H.split j
  obtain ⟨h₀,h₁⟩ := H.area
  by_cases hj : j.val < 2*s
  · obtain ⟨had,hact⟩ := H.active j hj
    rw [free,ite_eq_left hact] at hw hd
    have hh := ht hj
    have hu : singles q s j = 0 := ite_eq_left hj
    have he : squares q s j = 2*size q s j+3*triples q s j := by
      unfold squares
      omega
    rw [he]
    have h₂ : (q+1)^2 = q^2+2*q+1 := by ring
    rcases high_cases s j with hj'|hj'
    · have hk : high s (cycle A j) = 1 := by omega
      simp only [size,hk,hj',add_zero]
      omega
    have hk : high s (cycle A j) = 0 := by omega
    simp only [size,hk,hj',add_zero]
    omega
  obtain ⟨hj',hk⟩ := passive j (le_of_not_gt hj)
  simp only [size,squares,hj',hk,add_zero,singles,ite_eq_right hj]
  unfold free at hw hd
  split at hw <;> split at hd <;> omega

end RankCompetition.TR05.Jet.Cluster.EdgeEven.Limits
