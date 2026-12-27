module

public import StructureCompetition.PencilSelection.AlignedRows

/-!
# Center the first output along any candidate approximation

PAIR-OBSTRUCTION.md §1. The weak targets have the required
vanishing row by the square condition. Translating to center the
upper approximant changes neither its program nor either limit.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {F G f g : ℝ[X]}

theorem octic_aligned (P : Prefix) : P.H ∈ alignedRows 2 0 := by
  rw [aligned_iff]
  refine ⟨(degree_H P).le,?_⟩
  change P.H.coeff 7 = _
  rw [mul_zero,zero_mul]
  simp only [Prefix.H,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  norm_num

theorem quartic_aligned (P : Prefix) : P.L ∈ alignedRows 1 0 := by
  rw [aligned_iff]
  refine ⟨(degree_L P).le,?_⟩
  change P.L.coeff 3 = _
  rw [mul_zero,zero_mul]
  simp only [Prefix.L,quartic,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  norm_num

theorem prefix_aligned (P : Prefix) : P.V ≤ alignedRows 3 0 := by
  have ht := aligned_mul (i := 2) (j := 1) (by decide) (by decide)
    (octic_aligned P) (quartic_aligned P)
  exact augment_le (aligned_lower (k := 3) (bounded_U P) (by decide)) ht

theorem square_centered (h : F ∈ P.V*P.V) : F.coeff 23 = 0 := by
  have he := (aligned_iff.mp (aligned_square (by decide) (prefix_aligned P) h)).2
  simpa only [mul_zero,zero_mul] using he

def CenteredApprox (F G : ℝ[X]) : Prop :=
  ∃ p q : ℕ → ℝ[X], CoeffLimit p F ∧ CoeffLimit q G ∧
    ∀ᶠ n in atTop, StandardPair (p n) (q n) ∧ (p n).coeff 23 = 0 ∧ Joint24 (p n) (q n)

theorem JointLimit.centered (h : JointLimit F G) (hs : StandardPair F G) (hz : F.coeff 23 = 0) :
    CenteredApprox F G := by
  obtain ⟨p,q,hp,hq,he⟩ := h.standard hs
  let u : ℕ → ℝ := fun n => centerShift (p n)
  have hu : Tendsto u atTop (𝓝 0) := by
    have hl := (hp 23).neg.div_const 24
    rw [hz,neg_zero,zero_div] at hl
    exact hl
  have ha := hp.translate hu hs.deg1.le (he.mono fun _ hn => hn.1.deg1.le)
  have hb := hq.translate hu hs.deg2.le (he.mono fun _ hn => hn.1.deg2.le)
  rw [taylor_zero] at ha hb
  refine ⟨_,_,ha,hb,?_⟩
  filter_upwards [he] with n hn
  exact ⟨hn.1.translate _,hn.1.centered,hn.2.translate _⟩

theorem centered_iff (hs : StandardPair F G) (hz : F.coeff 23 = 0) :
    rho24 F G = 0 ↔ CenteredApprox F G := by
  rw [rho24_zero_iff hs.deg1.le (hs.deg2.trans_le (by decide))]
  constructor
  · exact fun h => h.centered hs hz
  rintro ⟨p,q,hp,hq,he⟩
  exact ⟨p,q,hp,hq,he.mono fun _ hn => hn.2.2⟩

theorem positive_pair_of_centered (hs : StandardPair F G) (hsq : F ∈ P.V*P.V)
    (h : ∀ v ∈ P.V, ∀ w ∈ P.V, ¬ CenteredApprox (F+v) (G+w))
    (hf : f ∈ P.plane F G) (hg : g ∈ P.plane F G) (hi : IndependentMod P.V f g) :
    0 < rho24 f g := by
  refine positive_pair_of_shifts hs ?_ hf hg hi
  intro v hv w hw hl
  apply h v hv w hw
  apply hl.centered (hs.old hv hw)
  rw [coeff_add,square_centered hsq,coeff_eq_zero_of_natDegree_lt ((bounded_V P _ hv).trans_lt (by decide : 12 < 23)),zero_add]

end
end StructureCompetition.PencilSelection
