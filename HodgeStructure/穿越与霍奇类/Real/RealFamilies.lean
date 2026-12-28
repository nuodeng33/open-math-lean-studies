import RealCapacity

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

namespace Renewal

open PowerSeries Block

variable {r m n d b N j : ℕ}

variable {e : ℕ} {A : Type} [Nonempty A]

abbrev Signed (r : ℕ) := {a : All r // RealModes (spectrum a)}
abbrev Positive (r : ℕ) := {a : All r // PositiveModes (spectrum a)}

def signedSpectrum (a : Signed r) := spectrum a.val
def positiveSpectrum (a : Positive r) := spectrum a.val

theorem PositiveModes.real {F : Modes r} (h : PositiveModes F) : RealModes F := by
  intro i
  obtain ⟨a,ha,_⟩ := h i
  exact ⟨a,ha⟩

/-- The powers of two give a real strictly positive example in every size. -/
def positivePoint (r : ℕ) : Positive r :=
  ⟨⟨(powers r).a,(powers r).nz,(powers r).inj⟩,by
    intro i
    refine ⟨(2:ℝ)^i.val,?_,pow_pos (by norm_num) _⟩
    change (2:ℂ)^i.val = _
    norm_cast⟩

instance (r : ℕ) : Nonempty (Positive r) := ⟨positivePoint r⟩
instance (r : ℕ) : Nonempty (Signed r) :=
  ⟨⟨(positivePoint r).val,(positivePoint r).property.real⟩⟩

theorem no_charge (F : A → Modes r) (hr : 2 ≤ r) (hm : r ≤ m)
    (hh : r ≤ e+1) (b N j : ℕ) (hj : 0 < j) : Covers (slack F m e b N) j := by
  let a : A := Classical.arbitrary A
  let x : Profile r := Classical.arbitrary _
  refine ⟨{(a,x)},singleton_nonempty _,by rw [card_singleton];omega,fun i => ⟨(a,x),mem_singleton_self _,?_⟩⟩
  rw [slack_iff F hr hm]
  exact fun _ hi hl => by omega

theorem family_score [TopologicalSpace A] (F : A → Modes r)
    (cont : ∀ i, Continuous (fun a => (F a).a i)) (hr : 2 ≤ r) (hm : r ≤ m)
    (b N e j : ℕ) (hN : 0 < N) (hj : 0 < j) {C : Prop} [Decidable C]
    (hc : Covers (slack F m e b N) j ↔ C) :
    BatchScore (response F (m := m) e b N (by omega)) j (if C then 0 else 1) := by
  rw [response_eq]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := continuous_score F cont hr hm b N e j hN hj hc
  obtain ⟨u,v⟩ := axes_components (slack F m e b N)
  exact ⟨h₁,h₂,h₃,u,v,h₄⟩

theorem positive_cover (hr : 2 ≤ r) (hm : r ≤ m)
    (b N e j : ℕ) (hj : 0 < j) :
    Covers (slack (@positiveSpectrum r) m e b N) j ↔ r ≤ e+1 ∨ N ≤ j*(e+1) := by
  rcases le_or_gt r (e+1) with hl|hl
  · exact iff_of_true (no_charge _ hr hm hl b N j hj) (Or.inl hl)
  rw [or_iff_right hl.not_ge]
  exact real_cover _ hr hm (fun a => a.property.real) hl (fun a => Or.inr a.property) b N j hj

theorem positive_score (hr : 2 ≤ r) (hm : r ≤ m)
    (b N e j : ℕ) (hN : 0 < N) (hj : 0 < j) :
    BatchScore (response (@positiveSpectrum r) (m := m) e b N (by omega)) j
      (if r ≤ e+1 ∨ N ≤ j*(e+1) then 0 else 1) :=
  family_score _ (fun i => (spectrum_cont r i).comp continuous_subtypeVal)
    hr hm b N e j hN hj (positive_cover hr hm b N e j hj)

end Renewal
end SpectralMenu
end
