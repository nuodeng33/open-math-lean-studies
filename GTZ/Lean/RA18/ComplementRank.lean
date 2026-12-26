module

public import RA18.ComplementContact
public import RA18.SparseContacts
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rank reduction by weighted orthogonal complementation. This
recovers the first two ranks and isolates the weighted six by three case. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

theorem below_one (hw : ∀ i, 0 < w i) (ht : ∑ i, w i < 1) (i : ι) : w i < 1 :=
  (single_le_sum (f := w) (fun j _ => (hw j).le) (mem_univ i)).trans_lt ht

theorem obstructed_lower (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (ht : ∑ i, w i < 1) (hb : Obstructed A w)
    (hm : ∀ k, 1 ≤ k → k < r → Weighted k) : 2*r ≤ Fintype.card ι := by
  classical
  have hr := obstructed_rank ha hw ht hb
  by_contra! h
  let s := Fintype.card ι - r
  have hc : r+s=Fintype.card ι := by unfold s;omega
  have hs : 1 ≤ s := by omega
  obtain ⟨B,hB,hh⟩ := paired_exists ha hw (below_one hw ht) hc
  have hl := hh.lost ha hB hw (below_one hw ht) hc hb
  have hf : Failing s := ⟨hs,_,ht,threshold_of_lost hB hw hl⟩
  exact (failing_iff.mp hf).2 (hm s hs (by omega))

theorem Extremal.size {A : Frame n r} {w : Fin n → ℝ} (he : Extremal A w) :
    2*r ≤ n := by
  have h := he.minimum
  simpa using obstructed_lower h.full h.pos he.budget h.lost he.smaller

theorem of_window (hr : 1 ≤ r) (hm : ∀ k, 1 ≤ k → k < r → Weighted k)
    (h : ∀ {κ : Type} [Fintype κ], 2*r ≤ Fintype.card κ →
      Fintype.card κ ≤ r*(r+1)/2 →
      ∀ (A : Matrix κ (Fin r) ℝ) (w : κ → ℝ), Function.Injective A.mulVec →
        LinearIndependent ℝ (moment A) → (∀ i, 0 < w i) → ∑ i, w i < 1 → ¬ Obstructed A w) :
    Weighted r := by
  by_contra hn
  obtain ⟨_,_,ht,n,A,w,ha,hw,hb,rfl⟩ := failing_iff.mpr ⟨hr,hn⟩
  obtain ⟨m,B,v,_,hu,hi,hl,hv,hB,hc⟩ := compress_threshold ha hw ht hb
  have ht' := hc.trans_lt ht
  exact h (obstructed_lower hi hv ht' hB hm) (by simpa using hu) B v hi hl hv ht' hB

theorem weighted_one : Weighted 1 := by
  apply of_window (by omega) (by intros;omega)
  intro κ _ hl hu
  omega

theorem weighted_two : Weighted 2 := by
  apply of_window (by omega)
  · intro k h₁ h₂
    rw [show k=1 by omega]
    exact weighted_one
  intro κ _ hl hu
  omega

theorem Extremal.rank {A : Frame n r} {w : Fin n → ℝ} (he : Extremal A w) :
    3 ≤ r := by
  have hl := he.size
  have hu := he.upper
  have hp := he.posRank
  by_contra! hn
  rcases (show r=1 ∨ r=2 by omega) with h|h <;> subst r <;> omega

theorem Extremal.six {A : Frame n 3} {w : Fin n → ℝ} (he : Extremal A w) :
    n = 6 := by
  have hl := he.size
  have hu := he.upper
  omega

end RA18.Weight
