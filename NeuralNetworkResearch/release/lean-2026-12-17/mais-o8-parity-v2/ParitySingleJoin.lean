import ParityJoint
import ParityRaySelected

/-! Exact §2 reduction. Visible endpoints already have a tie. The
actual two-tie theorem uses the physical 827 table, with no condition
on a choice of enumerator or a generic position exception. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed MeasureTheory Real Filter
open scoped Topology
open MAIS.CoinLine.ParityIsolation.Select

theorem two_terminal_ties {η s : ℝ} (he : 0 < η) (hs : 0 < s) :
    ∃ i j : Site, i ≠ j ∧ g (terminal η s) i = 0 ∧ g (terminal η s) j = 0 := by
  have hr : 0 < s/√η := by positivity
  obtain ⟨i,⟨hip,hic⟩,_⟩ := encoding_bijective (L:=L) 260 12 (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨j,⟨hjp,hjc⟩,_⟩ := encoding_bijective (L:=L) 265 24 (by decide) (by decide)
    (by decide) (by decide)
  exact ⟨i,j,fun eq => by subst j;omega, (tied_ray hr i).mpr ⟨1,le_rfl,by decide,hic,hip⟩,
    (tied_ray hr j).mpr ⟨2,by decide,by decide,hjc,hjp⟩⟩

def NoSingle (η : ℝ) : Prop :=
  ∀ᵐ S : State ∂volume, ∀ U, VisibleEnd η S U → energy (unpack S) ≤ 47/η →
    ¬ ∃! i : Site, g U i = 0

theorem ray_exact {η : ℝ} (he : 0 < η) : RayInput η ↔ NoSingle η := by
  constructor
  · intro hr
    filter_upwards [hr] with S h
    intro U hv hE hu
    obtain ⟨s,hs,rfl⟩ := h U hv hE
    obtain ⟨i,j,hn,hi,hj⟩ := two_terminal_ties he hs
    exact hn (hu.unique hi hj)
  · intro hn
    filter_upwards [hn] with S h
    intro U hv hE
    apply visible_two_tie_ray he hv hE
    obtain ⟨i,hi⟩ := hv.2.2.2.1
    by_contra h0
    exact h U hv hE ⟨i,hi,fun j hj => by
      by_contra hne
      exact h0 ⟨j,i,hne,hj,hi⟩⟩

theorem paper_of_noSingle_and_transverse
    (hr : ∀ᶠ η : ℝ in 𝓝 0, 0 < η → NoSingle η)
    (ht : ∀ᶠ η : ℝ in 𝓝 0, 0 < η → TransverseInput η) : PaperStatement := by
  refine paper_of_ray_and_transverse ?_ ht
  filter_upwards [hr] with η h
  exact fun he => (ray_exact he).mpr (h he)

end MAIS.CoinLine.Parity.Original

