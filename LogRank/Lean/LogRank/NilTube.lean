module

public import LogRank.NilContinuity

/-! Uniformity over all contractions follows by compactness, even if they depend on the scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology

variable [Fintype Z] [DecidableEq Z] {q : ℝ → Key Z d → ℝ} {ε : ℝ}

theorem read_limit {H : Arrays Z d} (hc : (0,H) ∈ conditions Z d)
    (hf : reduce s (ordinary (q 0)) = 0) {t : ℕ} (ht : t ≤ s) :
    Square.read (Matrix.of H) (q 0) t = 0 := by
  funext y
  have he (i : Fin t) : Consistent 0 ((Matrix.of H).col (y i)) := hc (y i)
  have hb := bounded_mixChain _ (fun i => (he i).at_zero)
  exact dot_zero (central_mixChain _ (fun i => (he i).1))
    (fun a ha l => (hb a ha l).trans ht) hf

theorem tube (hq : Continuous q) (hf : reduce s (ordinary (q 0)) = 0)
    (hε : 0 < ε) {t : ℕ} (ht : t ≤ s) :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ H : Op Z d, Moment.Contractive H →
      (∀ i, H.col i ∈ positive (nodes Z τ) ∅) →
      en (Square.read H (q τ) t) < ε^2 := by
  let V : Set (ℝ × Arrays Z d) := (conditions Z d)ᶜ ∪
    {p | en (Square.read (Matrix.of p.2) (q p.1) t) < ε^2}
  have hv : IsOpen V := (conditions_closed Z d).isOpen_compl.union
    (isOpen_lt (cont_all_read hq _) continuous_const)
  have hh : ({0} : Set ℝ) ×ˢ boxes Z d ⊆ V := by
    rintro ⟨τ,H⟩ ⟨hτ,_⟩
    obtain rfl : τ = 0 := hτ
    by_cases hu : (0,H) ∈ conditions Z d
    · right
      change en (Square.read (Matrix.of H) (q 0) t) < ε^2
      rw [read_limit hu hf ht,en,zero_dotProduct]
      exact sq_pos_of_pos hε
    exact Or.inl hu
  obtain ⟨U,W,hU,_,hu,hw,hs⟩ := generalized_tube_lemma isCompact_singleton
    (boxes_compact Z d) hv hh
  filter_upwards [hU.mem_nhds (hu (Set.mem_singleton (0:ℝ)))] with τ hτ
  intro H hH hpos
  have ht' : (τ,fun a i => H a i) ∈ V := hs ⟨hτ,hw (box_member hH)⟩
  have he : (τ,fun a i => H a i) ∈ conditions Z d :=
    fun i => compatible ((mem_positive _ _).mp (hpos i)).1
  exact ht'.resolve_left (fun h => h he)

theorem every_order (hq : Continuous q) (hf : reduce s (ordinary (q 0)) = 0)
    (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ t ≤ s, ∀ H : Op Z d, Moment.Contractive H →
      (∀ i, H.col i ∈ positive (nodes Z τ) ∅) →
      en (Square.read H (q τ) t) < ε^2 :=
  (eventually_all_finite (Set.finite_Iic s)).mpr (fun _ ht => tube hq hf hε ht)

end LogRank.NilTest
