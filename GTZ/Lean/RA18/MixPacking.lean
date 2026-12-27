module

public import RA18.MixCompact
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Arbitrarily long lists of pairwise disjoint response sets along a one-coordinate deformation. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Mixture
open Matrix Finset Decoder Filter Topology
open scoped Classical
variable {n r : ℕ} {V : Frame n r} {w : Fin n → ℝ} {i : Fin n} {F : Table n r}


variable {t : ℝ} {δ : ℝ}

theorem avoid {K : Set (Choice n r → ℝ)} (hk : IsCompact K)
    (h : Disjoint K (winning V t F)) (i : Fin n) :
    ∀ᶠ s : ℝ in 𝓝 0, Disjoint K (winning V t (curve F i s)) := by
  let C := {z : ℝ × (Choice n r → ℝ) | z.2 ∈ winning V t (curve F i z.1)}
  have hh : ({0} : Set ℝ) ×ˢ K ⊆ Cᶜ := by
    rintro ⟨s,p⟩ ⟨hs,hp⟩
    change s = 0 at hs
    subst s
    change p ∉ winning V t (curve F i 0)
    rw [start]
    exact Set.disjoint_left.mp h hp
  obtain ⟨U,W,hu,_,h0,hw,hc⟩ := generalized_tube_lemma isCompact_singleton hk
    (graph_closed V t F i).isOpen_compl hh
  filter_upwards [hu.mem_nhds (h0 (Set.mem_singleton (0:ℝ)))] with s hs
  exact Set.disjoint_left.mpr fun {p} hp hq => hc (Set.mk_mem_prod hs (hw hp)) hq

theorem near_disjoint (hv : Vᵀ * V = 1) (hn : 2 ≤ n)
    (hw : ∀ j, 0 < w j) (hi : w i < sq (Vᵀ *ᵥ Pi.single i 1)) (hf : saddle V w F) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, Disjoint (winning V (∑ j, w j) F)
      (winning V (∑ j, w j) (curve F i s)) := by
  have ht : Tendsto (fun s : ℝ => s^2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Continuous (fun x : ℝ => x^2) by fun_prop).tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sq_pos_of_pos hs
  filter_upwards [ht.eventually (escape_laws hv hn hw hi hf)] with s hs
  exact Set.disjoint_left.mpr (fun {p} hp hq =>
    hs (sq_nonneg _) p (by_weight hp) (by_weight hq))

theorem many (hv : Vᵀ * V = 1) (hn : 2 ≤ n)
    (hw : ∀ j, 0 < w j) (hi : w i < sq (Vᵀ *ᵥ Pi.single i 1)) (hf : saddle V w F)
    (hδ : 0 < δ) (N : ℕ) :
    ∃ s : Fin N → ℝ, (∀ j, 0 < s j ∧ s j < δ) ∧
      (∀ j, Disjoint (winning V (∑ j, w j) F)
        (winning V (∑ j, w j) (curve F i (s j)))) ∧
      Pairwise (fun j k => Disjoint (winning V (∑ j, w j) (curve F i (s j)))
        (winning V (∑ j, w j) (curve F i (s k)))) := by
  induction N with
  | zero => exact ⟨Fin.elim0,fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
  | succ N ih =>
    obtain ⟨s,hs,h0,hp⟩ := ih
    let W := fun z : ℝ => winning V (∑ j, w j) (curve F i z)
    have hc : ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ j, Disjoint (W (s j)) (W z) := by
      refine Filter.eventually_all.mpr (fun j => ?_)
      exact (avoid (winning_compact _ _ _) (h0 j).symm i).filter_mono nhdsWithin_le_nhds
    have hq : ∀ᶠ z : ℝ in 𝓝[>] 0, z < δ :=
      (gt_mem_nhds hδ : ∀ᶠ z in 𝓝 (0:ℝ), z < δ).filter_mono nhdsWithin_le_nhds
    obtain ⟨z,hz,hl,hu,hk⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
      (hq.and ((near_disjoint hv hn hw hi hf).and hc))).exists
    refine ⟨Fin.cons z s,?_,?_,?_⟩
    · exact Fin.cases ⟨hz,hl⟩ (fun j => hs j)
    · exact Fin.cases hu (fun j => h0 j)
    intro j k
    refine Fin.cases ?_ (fun a => ?_) j
    · refine Fin.cases ?_ (fun b _ => (hk b).symm) k
      exact fun h => (h rfl).elim
    refine Fin.cases (fun _ => hk a) (fun b h => @hp a b (fun e => h (congrArg Fin.succ e))) k

end RA18.Weight.Mixture
