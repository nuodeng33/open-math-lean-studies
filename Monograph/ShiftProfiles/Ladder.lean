module

public import ShiftProfiles.FirstPair

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule Variations.Route

variable {K : Type} [Field K] [CharZero K] {A : Finset ℕ}
  {n t i k M L N b r s : ℕ} {P : Route K} {X : Space K} {v : ℝ}

lemma gain (s : ℕ) : (3/2:ℝ)*((s:ℝ)-1) ≤ (grow s:ℝ)-1 := by
  have le : 3*s ≤ 2*grow s+1 := by unfold grow; omega
  have cast : 3*(s:ℝ) ≤ 2*(grow s:ℝ)+1 := by exact_mod_cast le
  linarith

theorem amplify_seed (ready : P.Ready n N L A)
    (h : P.Valid b n) (hk : k ≤ n) (pn : 0 < N)
    (lim : Limited r N (P.V k)) (robust : Robust r N X s)
    (hx : X ≤ low K M) (gap : M+2*r < L) (old : ∀ i ∈ A, X ≤ P.V i)
    (cut : ∀ i ∈ A, i < k) (sub : X ≤ P.V k) (size : t*(18*N) ≤ A.card) :
    (3/2:ℝ)^t * ((s:ℝ)-1) ≤ N := by
  induction t generalizing A L X s M with
  | zero =>
    have le : (s:ℝ) ≤ N := by exact_mod_cast lim _ (robust.long.mono sub)
    rw [pow_zero,one_mul];linarith
  | succ t ih =>
    rw [Nat.succ_mul] at size
    obtain ⟨J,m,l,Y,inc,count,more,ysub,low,newgap,early,strong⟩ :=
      ready.two_blocks h hk pn lim robust hx gap old cut sub (by omega)
    have next := ih more strong low newgap early (fun _ hi => cut _ (inc hi)) ysub (by omega)
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (gain s) (by positivity)).trans next

lemma rich_mono {D E : Finset ℕ} (h : Rich N M D) (sub : D ⊆ E) : Rich N M E :=
  h.trans (Finset.card_le_card (Finset.filter_subset_filter _ sub))

theorem cannot_be_wide (h : P.Valid b n) (hk : k ≤ n) (pn : 0 < N)
    (lim : Limited r N (P.V k)) (wide : Wide r (5*N) (P.V i) v)
    (big : (r:ℝ) < v) (goal : (s:ℝ)*(2*r+1) ≤ v)
    (ik : i ≤ k) (start : N ≤ i+2)
    (old : ∀ j ∈ A, i ≤ j) (cut : ∀ j ∈ A, j < k) (good : ∀ j ∈ A, P.Good N n j)
    (size : 20*N+t*(18*N) ≤ A.card) :
    (3/2:ℝ)^t * ((s:ℝ)-1) ≤ N := by
  obtain ⟨M,X,xsub,hx,rich,large,chosen⟩ := trim_wide h (ik.trans hk) start pn wide big
  have ready : P.Ready n N M A := fun j hj =>
    ⟨good j hj,rich_mono rich (h.subset (old _ hj) ((cut _ hj).le.trans hk))⟩
  obtain ⟨B,ba,count,more⟩ := ready.amplify h (by omega) (show 2*N ≤ A.card by omega)
  have gap : M+2*r < 2^2*M := by omega
  obtain ⟨C,mm,ll,Y,cb,total,last,ysub,low,newgap,early,strong⟩ :=
    first_pair more h hk pn lim chosen hx gap
      (fun _ hj => xsub.trans (h.mono (old _ (ba hj)) ((cut _ (ba hj)).le.trans hk)))
      (fun _ hj => cut _ (ba hj)) (xsub.trans (h.mono ik hk)) (by omega) goal
  exact amplify_seed last h hk pn lim strong low newgap early
    (fun _ hj => cut _ (ba (cb hj))) ysub (by omega)

end
end MultiplicationBudget.ShiftProfiles
