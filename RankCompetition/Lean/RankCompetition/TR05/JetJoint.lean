module

public import RankCompetition.TR05.JetPool

/-!
A joint growth theorem for the values of arbitrary independent polynomial paths in one chart.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {K Q I : Type} [Fintype K] [Fintype Q] [Fintype I] [DecidableEq K]
    (H : Chart K Q) (q l : I → ℕ)

theorem joint_gain (hq : ∀ i, 2*q i ≤ l i) {d : ℕ}
    (p : I → K → ℝ[X]) (hp : d ≤ finrank ℝ (pool H q l p))
    (m : I → ℕ) (hd : d + ∑ i, m i ≤ Fintype.card Q) :
    ∃ f, d + ∑ i, m i ≤ finrank ℝ (pool H q (fun i => l i + m i) f) := by
  generalize hs : ∑ i, m i = z at *
  induction z generalizing m with
  | zero =>
    have he (i) : m i = 0 := (sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (univ : Finset I)) => Nat.zero_le (m j))).mp hs i (mem_univ _)
    have h : (fun i => l i + m i) = l := funext fun i => by rw [he,add_zero]
    exact ⟨p,by rw [h,add_zero];exact hp⟩
  | succ z ih =>
    obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! h
      simp [h] at hs
    let n := Function.update m i (m i - 1)
    have hn : n i + 1 = m i := by simp [n,Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
    have hn' (j) (h : j ≠ i) : n j = m j := Function.update_of_ne h _ _
    have ht : ∑ j, n j = z := by
      rw [← add_sum_erase _ _ (mem_univ i)] at hs ⊢
      have he : ∑ j ∈ univ.erase i, n j = ∑ j ∈ univ.erase i, m j :=
        sum_congr rfl fun j hj => hn' j (mem_erase.mp hj).1
      omega
    obtain ⟨f,hf⟩ := ih n ht (by omega)
    exact pool_one H q (fun j => l j + n j) f i (d:=d+z) ((hq i).trans (Nat.le_add_right ..))
      (by omega) hf (l':=fun j => l j + m j) (by omega)
      (fun j h => by simp only [hn' j h])

end RankCompetition.TR05.Jet
