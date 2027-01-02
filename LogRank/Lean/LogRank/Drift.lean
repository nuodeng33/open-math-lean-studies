module

public import LogRank.DriftInitial

/-! Simultaneous directed quadratic measurements for arbitrary Boolean matrices at ordinary real rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Drift

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}

open LogRankConjecture

/-- Fix the initial bounded chart using the ordinary rank only. Even after
seeing that chart the target family can be any table of matrices of
squared Frobenius norm at most one, in any number of columns. -/
theorem unrestricted [Fintype X] [Fintype Y] [Nonempty Y]
    (g : X → Y → Bool) (hr : (commMatrix g).rank ≤ r) (hk : 1 ≤ k)
    {q n K : ℕ} (hq : 1000000 ≤ q) (hn : ReachCut.floorBase q ≤ n)
    (hK : K = n^(ReachCut.step q))
    (hsize : log ((demand r:ℝ)+1) ≤ ReachCut.factor q * (log (K:ℝ))^2) :
    ∃ (i : ℕ) (z : X → Fin i → ℝ) (f : X → Y → Key (Fin i) (2*k) → ℝ),
      i ≤ r+1 ∧ (∀ x, en (z x) ≤ 1) ∧ (∀ x, listRank (f x) ≤ r+1) ∧
      (∀ x y, Normalized g z (fun _ => univ) 2 (height r+10) k x y (f x y)) ∧
      ∀ (H : Type) [Fintype H] (F : X → Y → Matrix (Key (Fin i) (2*k)) H ℝ),
        (∀ x y, Angle.mass (F x y) ≤ 1) →
        ∀ (D : ℝ), 2*(k:ℝ) ≤ D →
          Recorded g z (fun _ => 1) (fun _ => univ) 2 (height r+10) k k f F
            (1+(2*(k:ℝ))⁻¹) D K (2*k) (height r+1) (widthBill r K) 2 := by
  obtain ⟨e,p,h,hp⟩ := ReachCut.choose hq hn hK hsize
  have ha : r+1 ≤ 2^(height r+10) :=
    (show r+1 ≤ 2^height r from lt_two_height r).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨i,z,f,hi,hz,hf,hres⟩ := initial hr hk ha
  refine ⟨i,z,f,hi,hz,hf,fun x y => (hres x y).1,?_⟩
  intro H _ F hF D hD
  have hb : 1 ≤ 2*(k:ℝ) := by exact_mod_cast (show 1 ≤ 2*k by omega)
  have hw := width_start (k := height r) z (by decide : 2 ≤ 2)
    (by rw [Fintype.card_fin]; exact hi.trans (lt_two_height _))
  exact actual h hp (fun _ => ⟨le_rfl,hk⟩) hk (by decide) (by decide)
    hw (width_bound _ _) hb rfl hD (2*k) (by omega) le_rfl
    (fun _ => univ_nonempty) hf hres hF

end LogRank.Drift
