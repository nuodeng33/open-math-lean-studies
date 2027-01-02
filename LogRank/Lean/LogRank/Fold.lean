module

public import LogRank.FoldChosen
public import LogRank.Drift

/-! From ordinary real rank to adaptive tests of actual sign differences, including the cost of all retries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}
    {x : X} {K m n h l W a N t : ℕ}


open LogRankConjecture
open Drift (demand widthBill width_bound initial)

/-- After the fixed input chart is selected, the length test and
the rule producing its target direction are entirely free. -/
theorem unrestricted [Fintype X] [Fintype Y] [Nonempty Y]
    (g : X → Y → Bool) (hr : (commMatrix g).rank ≤ r) (hk : 1 ≤ k)
    {q n K : ℕ} (hq : 1000000 ≤ q) (hn : ReachCut.floorBase q ≤ n)
    (hK : K = n^(ReachCut.step q))
    (hsize : log ((demand r:ℝ)+1) ≤ ReachCut.factor q * (log (K:ℝ))^2) :
    ∃ (i : ℕ) (z : X → Fin i → ℝ) (f : X → Y → Key (Fin i) (2*k) → ℝ),
      i ≤ r+1 ∧ (∀ x, en (z x) ≤ 1) ∧ (∀ x, listRank (f x) ≤ r+1) ∧
      (∀ x y, Normalized g z (fun _ => univ) 2 (height r+10) k x y (f x y)) ∧
      ∀ (D : ℝ), 2*(k:ℝ) ≤ D →
        ∀ (m h : ℕ) (P : X → Y → Guide m (2*k) h) (W : ℕ) (a : ℕ → ℝ)
          (p : X → Y → Key (Fin i) m → ℝ) (ρ : ℝ), 0 ≤ ρ → ∀ t : ℕ,
          Chosen g z (fun _ => 1) (fun _ => univ) 2 (height r+10) k k f
            (1+(2*(k:ℝ))⁻¹) D K (2*k)
            (height r+1+(widthBill r K+6)*(2*k)+height t) 2 P W a p ρ t := by
  obtain ⟨e,p,h,hp⟩ := ReachCut.choose hq hn hK hsize
  have ha : r+1 ≤ 2^(height r+10) :=
    (show r+1 ≤ 2^height r from lt_two_height r).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨i,z,f,hi,hz,hf,hres⟩ := initial hr hk ha
  refine ⟨i,z,f,hi,hz,hf,fun x y => (hres x y).1,?_⟩
  intro D hD m h' P W a p' ρ hρ t
  have hb : 1 ≤ 2*(k:ℝ) := by exact_mod_cast (show 1 ≤ 2*k by omega)
  have hw := width_start (k := height r) z (by decide : 2 ≤ 2)
    (by rw [Fintype.card_fin]; exact hi.trans (lt_two_height _))
  exact Fold.actual h hp (fun _ => ⟨le_rfl,hk⟩) hk (by decide) (by decide)
    hw (width_bound _ _) hb rfl hD (2*k) (by omega) le_rfl
    hf hres (fun _ => univ_nonempty) P W a p' hρ (lt_two_height t)

end LogRank.Fold
