module

public import StructureCompetition.BinaryForms.CenteredArcs

/-! Bound the product for any one direction by removing a farthest sample at every step. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ} {A : Finset (ℝ × ℝ)}

theorem CriticalFrame.farthest (h : CriticalFrame d P b S) (hd : 0<d)
    (γ : ℝ) (ξ : ℝ × ℝ → ℝ) (ha : A⊆fullArcs d P b S)
    (hx : ∀ u∈A, ξ u∈Ioo u.1 u.2) (hk : 2≤A.card) :
    ∃ u∈A, |sin (ξ u-γ)|≤|cos ((A.card-2:ℕ)*step (2*d))| := by
  obtain ⟨u,hu,hv⟩ := Finset.exists_max_image A (fun v => centerDist γ (ξ v))
    (Finset.card_pos.mp (by omega))
  have hh := h.center_count hd γ ξ ha hx hk _ hv
  have hi := (center_bounds γ (ξ u)).2
  refine ⟨u,hu,?_⟩
  rw [centered_sine]
  apply le_trans _ (le_abs_self _)
  apply cos_le_cos_of_nonneg_of_le_pi _ (hi.trans (by linarith only [pi_pos]))
  · rw [step,←mul_div_assoc,div_le_iff₀ (by positivity)]
    rw [Nat.cast_sub hk]
    push_cast
    linarith only [hh]
  exact mul_nonneg (Nat.cast_nonneg _) (step_positive (by omega)).le

theorem CriticalFrame.extra_cos (h : CriticalFrame d P b S) (hd : 0<d)
    (γ : ℝ) (ξ : ℝ × ℝ → ℝ) (ha : A⊆fullArcs d P b S)
    (hx : ∀ u∈A, ξ u∈Ioo u.1 u.2) (hk : 2≤A.card) :
    ∏ u∈A, 2*|sin (ξ u-γ)| ≤
      4*(∏ j∈Finset.Ico 1 (A.card-1), 2*|cos (j*step (2*d))|) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases he : A.card=2
    · have hh := Finset.prod_le_prod₀ (s := A) (f := fun u => 2*|sin (ξ u-γ)|)
        (g := fun _ => 2) (fun _ _ => by positivity) (fun u _ => by
          linarith only [abs_sin_le_one (ξ u-γ)])
      rw [Finset.prod_const,he] at hh
      norm_num [he] at hh ⊢
      exact hh
    obtain ⟨u,hu,hv⟩ := h.farthest hd γ ξ ha hx hk
    have hm := ih (A.erase u) (Finset.erase_ssubset hu)
      ((Finset.erase_subset _ _).trans ha) (fun v hw => hx v (Finset.mem_of_mem_erase hw))
      (by rw [Finset.card_erase_of_mem hu];omega)
    rw [Finset.card_erase_of_mem hu,show A.card-1-1=A.card-2 by omega] at hm
    have hp := mul_le_mul hm (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ)≤2))
      (by positivity) (mul_nonneg (by norm_num)
        (Finset.prod_nonneg (fun _ _ => by positivity)))
    rw [Finset.prod_erase_mul _ _ hu,mul_assoc (4:ℝ),←Finset.prod_Ico_succ_top
      (by omega : 1≤A.card-2),show A.card-2+1=A.card-1 by omega] at hp
    exact hp

theorem CriticalFrame.extra_product (h : CriticalFrame d P b S) (hd : 0<d)
    (γ : ℝ) (ξ : ℝ × ℝ → ℝ)
    (hx : ∀ u∈fullArcs d P b S, ξ u∈Ioo u.1 u.2) (hk : 2≤(fullArcs d P b S).card) :
    ∏ u∈fullArcs d P b S, 2*|sin (ξ u-γ)| ≤ productCap d (d-(fullArcs d P b S).card) :=
  (h.extra_cos hd γ ξ (Finset.Subset.refl _) hx hk).trans (cosine_cap hd hk h.missing.1)

end
end StructureCompetition.BinaryForms
