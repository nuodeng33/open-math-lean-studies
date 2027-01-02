import PoleRankSpectrum
import PoleRankCounts

namespace PoleRank
open Matrix

variable {ι P J W : Type*} [Fintype ι]

theorem radiusFormula (H R : ℝ) (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℝ) * (H ^ (n-1) * (H / R)) =
     n.factorial * H^n / R := by
  rw [← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, ← mul_div_assoc]

def fits (C : Chart ι P J W) (B : Set W) (H R : ℝ) : Prop :=
  ∀ w ∈ B, small (C.rows w) C.x H (H / R)

def fixedOn (C : Chart ι P J W) (p : P) (B : Set W) : Prop :=
  ∀ w ∈ B, C.fixed p w

def covers (C : Chart ι P J W) (B : Set W) (l : ℕ) (wt : ℕ → ℕ) (a : ℕ) : Prop :=
  ∀ p q : P, p ≠ q → fixedOn C p B → fixedOn C q B →
    a ≤ count l wt catalan ∨ a ≤ count l wt uMoment

theorem planeUnique (C : Chart ι P J W) (B : Set W)
    (l : ℕ) (wt : ℕ → ℕ) (a : ℕ)
    (cv : covers C B l wt a) (large : count l wt catalan < a)
    (p q : P) (hp : fixedOn C p B) (hq : fixedOn C q B) : p = q := by
  by_contra contra
  exact (not_le.mpr large) ((cv p q contra hp hq).elim id
    (fun h => h.trans (compareCount l wt)))

theorem adjacent (C : Chart ι P J W) (B D : Set W)
    (H R δ : ℝ) (size : 0 < Fintype.card ι) (hH : 1 ≤ H) (hR : 0 < R)
    (smallEnough : (Fintype.card ι).factorial * H^(Fintype.card ι) / R ≤ δ)
    (hn : δ ≤ C.radius) (hb : fits C B H R) (hd : fits C D H R) :
    ∃ y, near C.x y δ ∧ fixedOn C (C.plane y) B ∧ fixedOn C (C.plane y) D := by
  classical
  let S : Set (ι → ℤ) := {z | ∃ w ∈ B ∪ D, z ∈ C.rows w}
  have hs : small S C.x H (H/R) := by
    rintro z ⟨w, hw, hz⟩
    exact hw.elim (fun k => hb w k z hz) (fun k => hd w k z hz)
  obtain ⟨y, hy, close⟩ := correct S C.x H (H/R) hH
    (div_nonneg (zero_le_one.trans hH) hR.le) hs
  have h : near C.x y δ := by
    intro i
    apply le_trans (close i)
    rwa [radiusFormula H R _ size]
  have f (w : W) (hw : w ∈ B ∪ D) : C.fixed (C.plane y) w :=
    C.extract y (fun i => (h i).trans hn) w (fun z hz => hy z ⟨w, hw, hz⟩)
  exact ⟨y, h, fun w hw => f w (Or.inl hw), fun w hw => f w (Or.inr hw)⟩

end PoleRank
