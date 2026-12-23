module

public import StructureCompetition.PencilSelection.PlaneStages

/-!
# Normal form along a full six-gate flag

ONE-DIRECTION-SHARED.md §1. Normalize the quartic and choose one
generator each at the next two stages. Terms of higher degree in
the moving fourth generator are retained.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open ThreeShared

variable {m : ℕ} {U : Reg} (D : MovingFlag m U)

theorem flag_quartic (hm : 2 ≤ m) (h : limits (D.layer 2) = early) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, D.layer 2 n = drift (τ n) := by
  have hx : (X^4:ℝ[X]) ∈ limits (D.layer 2) := by rw [h];exact early_X4
  obtain ⟨p,hp,he⟩ := hx
  have h4 : Tendsto (fun n => (p n).coeff 4) atTop (𝓝 1) := by simpa using hp 4
  have h3 : Tendsto (fun n => (p n).coeff 3) atTop (𝓝 0) := by simpa using hp 3
  let τ (n : ℕ) := (p n).coeff 3 / (p n).coeff 4
  refine ⟨τ,by simpa only [τ,zero_div] using! h3.div h4 one_ne_zero,?_⟩
  filter_upwards [he,h4.eventually_ne one_ne_zero] with n hn hne
  have hr := D.next 1 hm n
  rw [one_full (D.runs 1 (by omega) n) (D.ranks 1 (by omega) n)] at hr
  have hs : tilted (τ n) ∈ D.layer 2 n :=
    quartic_strip (program_contains hr) hn (program_degree (D.runs 2 hm n) _ hn) hne
  have out : tilted (τ n) ∉ first := by
    apply above_bound (program_degree program_first)
    have hd : (tilted (τ n)).natDegree = 4 := by unfold tilted;compute_degree!
    rw [hd];decide
  exact gate_generated hr hs out

theorem flag_generator (i : ℕ) (hi : i < m) (p : ℝ[X])
    (hp : p ∈ limits (D.layer (i+1))) (hd : 2^i < p.natDegree) :
    ∃ x : ℕ → ℝ[X], CoeffLimit x p ∧ ∀ᶠ n in atTop,
      x n ∈ D.layer i n * D.layer i n ∧ D.layer (i+1) n = augment (D.layer i n) (x n) := by
  obtain ⟨x,hx,h⟩ := hp
  have hn : p.coeff p.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    rintro rfl
    simp at hd
  refine ⟨x,hx,?_⟩
  filter_upwards [h,(hx _).eventually_ne hn] with n hmem hne
  have out : x n ∉ D.layer i n :=
    above_bound (program_degree (D.runs i hi.le n)) (hd.trans_le (le_natDegree_of_ne_zero hne))
  have hs := D.next i hi n
  exact ⟨gate_square hs (program_contains (D.runs i hi.le n) initial_one) hmem,
    gate_generated hs hmem out⟩

theorem StandardPair.normal {P : Prefix} {A G : ℝ[X]} (h : StandardPair A G)
    (D : MovingFlag 6 (P.plane A G)) : NormalPrefix P (D.layer 4) := by
  obtain ⟨τ,ht,h2⟩ := flag_quartic D (by decide) (h.limit_E D)
  obtain ⟨u,hu,h3⟩ := flag_generator D 2 (by decide) P.H
    (by rw [h.limit_U D];exact H_mem P) (by rw [degree_H];decide)
  obtain ⟨v,hv,h4⟩ := flag_generator D 3 (by decide) P.T
    (by rw [h.limit_V D];exact T_mem P) (by rw [degree_T];decide)
  refine ⟨τ,u,v,ht,hu,hv,?_⟩
  filter_upwards [h2,h3,h4] with n hE hU hV
  rw [hE] at hU
  rw [hU.2] at hV
  exact ⟨hU.1,hV⟩

end
end StructureCompetition.PencilSelection
