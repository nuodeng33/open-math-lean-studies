module

public import LogRank.SieveSingle

/-! Exact minimax cost for one label in the original crossed estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Sieve

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t a e r : ℕ}
variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
  {A : Y → Matrix H I ℝ} {F : Y → Matrix H J ℝ}
  {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ}
  {U V T : Finset Y}



/-- The guarantee quantifies over all input dimensions. The tester can pick the width. -/
def Single (n : ℕ) (τ W : ℝ) : Prop :=
  ∀ (H I : Type) [Fintype H] [Fintype I] (A : Matrix H I ℝ),
      A.rank ≤ n → LogRank.Angle.mass A ≤ 1 →
      ∃ (J : Type) (_inst : Fintype J) (R : Matrix H J ℝ), LogRank.Angle.mass R ≤ 1 ∧
      ∀ (L K : Type) [Fintype L] [Fintype K],
      ∀ (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ) (b : K → ℝ),
      Contractive Q → Contractive S → b ⬝ᵥ b ≤ 1 →
      flat (A * Sᵀ) = Qᵀ *ᵥ b →
      (∀ w, w ⬝ᵥ w = 1 → probe Q R w ≤ W⁻¹) → opLE (A * Sᵀ) τ

theorem single_iff {n : ℕ} {τ W : ℝ}
    (hn : 0 < n) (ht : 0 < τ) (hn' : (n:ℝ) * τ^2 < 1) (hp : 0 < W) :
    Single n τ W ↔ n ≤ W * τ^2 := by
  constructor
  · intro h
    by_contra! hh
    obtain ⟨A,_,ha,hr⟩ := sharp_floor hn ht hn' hp hh
    obtain ⟨J,iJ,R,hR,hc⟩ := h _ _ (A ()) (ha ()).2.le (ha ()).1
    obtain ⟨Q,S,hQ,hS,he,hw,hnc⟩ := hr J R hR
    have hgood := hc Unit Unit Q S (fun _ => 1) hQ hS (by simp [dotProduct]) (he ()) hw
    have hx : () ∈ small {()} A S τ := mem_filter.mpr ⟨by simp,hgood⟩
    have ha' := card_pos.mpr (show (small {()} A S τ).Nonempty from ⟨(),hx⟩)
    have hb' := hnc {()} (singleton_nonempty _)
    rw [card_singleton] at hb'
    omega
  intro hw H I _ _ A ha _
  obtain ⟨R,hR,h⟩ := uniform_test hn ((Matrix.finrank_range_mulVecLin A).trans_le ha) ht hp hw
  refine ⟨H,inferInstance,R,hR,?_⟩
  intro L K _ _ Q S b _ _ hb he hq
  refine h L K Q _ b ?_ hb he hq
  rintro _ ⟨x,rfl⟩
  exact ⟨Sᵀ *ᵥ x,by rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec]⟩

end LogRank.Sieve
