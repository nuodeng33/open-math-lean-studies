module

public import LogRank.TwiceRise
public import LogRank.TwiceClose

/-! For k from six through eleven the second order alone is necessary and sufficient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X : Type} {m D : ℕ} {δ θ L R ε : ℝ}

open NilTest
variable {T : Finset ℕ}

theorem from_two (hk : 6 ≤ k) (hk' : k ≤ 11) (hd : 2*k ≤ d) (hT : 2 ∈ T) :
    CoversFits T k d 1 := by
  intro X Z _ _ z x _ p a L R ε ha ho he hl ht hr hs hp hz hn
  dsimp only
  intro _ _ hall
  have hobs : ∀ H : Op Z d, Moment.Contractive H → (∀ i, H.col i ∈ positive z x) →
      en (Square.read H (residue L a p) 2) ≤ ε^2*(1+Angle.mass H) := by
    simpa only [unit_pos,residue] using hall 2 hT
  have hε := ha.trans_le ho
  obtain ⟨r,h₁,h₂,rfl',h₃⟩ := scale_root hk hk' hl ht hε he hr hs
  have hL : 0 < L := (show 0 < 2*(k:ℝ) by positivity).trans_le hl
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hδ : 0 < (L*R)⁻¹ := by positivity
  have h : k ≤ d := by omega
  rw [one_mul]
  rcases le_total ε ((1/12:ℝ)^4) with he'|he'
  · subst ε
    have hv := triple (z := R • z) (x := x) (by omega) h hk' h₁ h₂ hδ h₃ hp hz hn ha ho
      (fun _ hv hn => damped_probe hε hr hobs hv hn) he'
    exact close_ball h hp hz hr hv (by rw [← pow_mul])
  have hh : (L*R)⁻¹ ≤ 1/12 :=
    h₃.trans (div_le_div_of_nonneg_right (pow_le_one₀ h₁.le h₂) (by norm_num))
  exact close_ball h hp hz hr (initial_ball _ _ _ hδ.le
    ((truncate_en _ h).trans (shrink_one hδ.le (by linarith only [hh]) hn hz)))
    ((pow_le_pow_left₀ hδ.le hh 4).trans he')

theorem schedule_to_eleven (hk : 6 ≤ k) (hk' : k ≤ 11) (hd : 2*k ≤ d) :
    (∃ C : ℝ, CoversFits T k d C) ↔ 2 ∈ T :=
  ⟨fun ⟨_,h⟩ => h.two_mem hk hd,fun ht => ⟨1,from_two hk hk' hd ht⟩⟩

theorem minimum_to_eleven (hk : 6 ≤ k) (hk' : k ≤ 11) (hd : 2*k ≤ d) :
    (∃ C : ℝ, CoversMin T k d C) ↔ 2 ∈ T :=
  (exists_congr fun _ => minimum_iff (by omega) hd).trans (schedule_to_eleven hk hk' hd)

end LogRank.PairTest
