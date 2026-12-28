module

public import LogRank.LabelMarker

/-! Every diagonal block contains both colours. A perturbation can be any
Boolean table, without either an implementation or a factorization by rectangles. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


variable {q k R : ℕ} {g : Indexed n q → Indexed n q → Bool}

theorem noisy_rank_lower (B : Board n) (hn : 0 < n) (g : Indexed n q → Indexed n q → Bool) :
    q ≤ (bitMatrix (noisy B g)).rank + (bitMatrix g).rank :=
  (visible B hn g (origin n)).trans (Nat.add_le_add
    (rank_pullInputs (noisy B g) (fiber (origin n)) (fiber (origin n))) le_rfl)

theorem noisy_visible (B : Board n) (hn : 0 < n)
    (hg : (bitMatrix g).rank + 1 < q) (x : Square n) (b : Bool) :
    ∃ i j, noisy B g (fiber x i) (fiber x j) = b := by
  by_contra! h
  have he (i j : Fin q) : noisy B g (fiber x i) (fiber x j) = (!b) := by
    specialize h i j
    cases b <;> cases hv : noisy B g (fiber x i) (fiber x j) <;> first | rfl | exact False.elim (h hv)
  have hr : (bitMatrix (fun i j => noisy B g (fiber x i) (fiber x j))).rank ≤ (!b).toNat :=
    bit_block_rank (f := noisy B g) (fiber x) (fiber x) he
  have ht := visible B hn g x
  have hy : (!b).toNat ≤ 1 := by cases b <;> decide
  omega

theorem patch_rank (B : Board n) {I : Type} [Fintype I] (a : I → Square n) (s t : Fin q)
    (hg : (bitMatrix g).rank ≤ R)
    (hr : (bitMatrix (fun i j => noisy B g (a i,s) (a j,t))).rank ≤ k) :
    (bitMatrix (fun i j => relation B (a i) (a j))).rank ≤ 2*(k+1)*(R+1) := by
  let J (i j : I) := mark B q (a i,s) (a j,t)
  have hh : (bitMatrix J).rank + 1 ≤ 2*(k+1)*(R+1) := by
    have h := change_cap hr ((rank_pullInputs g (fun i => (a i,s)) (fun j => (a j,t))).trans hg)
    have he : changeBy (fun i j => noisy B g (a i,s) (a j,t))
        (fun i j => g (a i,s) (a j,t)) = J := by
      funext i j
      simp [noisy,changeBy,J]
    rwa [he] at h
  by_cases he : s = t
  · have hx : (fun i j => relation B (a i) (a j)) = flipBits J := by
      funext i j
      simp [flipBits,J,mark,he]
    rw [hx]
    exact (flip_rank_le J).trans hh
  have hx : (fun i j => relation B (a i) (a j)) = J := by
    funext i j
    simp [J,mark,he]
  rw [hx]
  omega

end LogRank.BlockLift
