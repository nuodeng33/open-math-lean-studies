module

public import LogRank.AllPriorsProtocol
public import LogRank.MenuStable
public import LogRank.LargeBlockLibrary

/-! From an information bound on one table to a finite menu fixed
before the target, and conversely. Both directions also apply to
the displaced observations in MenuStable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open StructureCompetition
variable {X Y : Type} [Fintype X] [Fintype Y]
    {I : Type} [Finite I] [Nonempty I]
    {f : X → Y → Bool} {b : Bool} {L d : ℕ} {δ : ℝ}
    {S : Bool → I → Set ℝ} {K : Bool → Set ℝ}

theorem Fits.menu (h : Fits f L) (b : Bool) :
    MenuBound f b (2^totalBits (bitMatrix f).rank L) :=
  (covers_iff_menu f b (Nat.two_pow_pos _)).mp (h.protocol.covers b)

theorem Fits.observed (h : Fits f L) (b : Bool) {T : I → Set ℝ} {U : Set ℝ}
    (obs : MenuObservation f b T U δ) :
    W T U (2^totalBits (bitMatrix f).rank L) ≤ 2*δ :=
  obs.encode (Nat.two_pow_pos _) (h.protocol.covers b)

theorem fits_of_colors [Nonempty X] [Nonempty Y]
    (h : ∀ b, Covers f b (2^d)) :
    Fits f ((d+1)*(height (bitMatrix f).rank+1)) := by
  apply fits_of_computes
  exact computes_cover_height (h false) (h true) (by rw [pow_succ,Nat.mul_two])

theorem fits_of_menus [Nonempty X] [Nonempty Y]
    (hm : ∀ b, MenuBound f b (2^d)) :
    Fits f ((d+1)*(height (bitMatrix f).rank+1)) :=
  fits_of_colors fun b => (covers_iff_menu f b (Nat.two_pow_pos d)).mpr (hm b)

theorem observed_gap [Nonempty X] [Nonempty Y] (obs : ∀ b, MenuObservation f b (S b) (K b) δ)
    (h : ¬ Fits f ((d+1)*(height (bitMatrix f).rank+1))) :
    ∃ b, 1-2*δ ≤ W (S b) (K b) (2^d) ∧
      1-4*δ ≤ W (S b) (K b) (2^d) - W_inf (S b) (K b) ∧
      1-4*δ ≤ Gamma (S b) (K b) := by
  have hh : ¬ ∀ b, Covers f b (2^d) := fun hc => h (fits_of_colors hc)
  obtain ⟨b,hb⟩ := not_forall.mp hh
  exact ⟨b,(obs b).gap (Nat.two_pow_pos _) hb⟩

end LogRank.Signal
