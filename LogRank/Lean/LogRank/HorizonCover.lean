module

public import LogRank.HorizonRecover
public import LogRank.HorizonEven

/-! Testing orders between two and the damping threshold suffices at the original price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Horizon

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
open Grade
variable {X : Type} {n D N G : ℕ} {a L R ε : ℝ}

open NilTest
variable {T : Finset ℕ}

theorem cover (hk : 1 ≤ k) (hd : 2*k ≤ d)
    (hT : ∀ s : ℕ, 2 ≤ s → 2*s < k → s ∈ T) :
    CoversFits T k d (NilTest.fee k d) := by
  intro X Z _ _ z x f p a L R ε ha hoff hε hl ht hR hr _ hz hn
  dsimp only
  intro _ hq hw
  have hwatch : Screen (fun _ => 1) d z x (quad (-a) (damp Z d L *ᵥ p)) k L ε := by
    intro t h₁ _ hneed H hH hpos
    have hL : 0 < L := (show 0 < 2*(k:ℝ) by positivity).trans_le hl
    have htk : 2*t < k := by
      by_contra! hh
      exact hneed.not_ge ((pow_le_pow_of_le_one (by positivity)
        (div_le_one_of_le₀ hl hL.le) hh).trans ht)
    rcases eq_or_lt_of_le h₁ with rfl|h₂
    · rw [unit_pos] at hpos
      have hv := (Square.vanishes_iff z x (scalarColumn
        (quad (-a) (damp Z d L *ᵥ p)))).mpr (fun i _ => hq i)
      rw [← Square.measure_single]
      refine (Square.measure_one z x H _ hv hpos).le.trans ?_
      exact mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one (Angle.mass_nn H))
    exact hw t (hT t h₂ htk) H hH hpos
  have hlow : Low (fun _ => 1) d p := fun w hw => False.elim (hw.not_ge (unit_cap w))
  obtain ⟨g,_,_,hg,hcost⟩ := screen_recover (fun _ => 1) d z x
    (fun _ => ⟨le_rfl,by change 1 ≤ d; omega⟩) (by omega) hlow hk hd hn hz hl
    ht (ha.trans_le hoff) hε R hR hr (-a) (by rw [abs_neg,abs_of_pos ha]; exact hoff) hwatch
  exact ⟨g,hg,hcost⟩

theorem minimum_cover (hk : 1 ≤ k) (hd : 2*k ≤ d)
    (hT : ∀ s : ℕ, 2 ≤ s → 2*s < k → s ∈ T) :
    CoversMin T k d (NilTest.fee k d) :=
  (minimum_iff hk hd).mpr (cover hk hd hT)

theorem minimum_even (hk : 1 ≤ k) (hd : 2*k ≤ d)
    (hT : ∀ s : ℕ, 1 ≤ s → 4*s < k → s+s ∈ T) :
    ∃ C : ℝ, CoversMin T k d C :=
  (exists_congr fun _ => minimum_iff hk hd).mpr (even_cover hk hd hT)

end LogRank.Horizon
