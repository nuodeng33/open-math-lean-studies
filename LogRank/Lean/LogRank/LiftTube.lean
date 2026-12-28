module

public import LogRank.LiftRead

/-! Uniform smallness for all lifted probes without choosing a basis of their span. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {I : Type} {b t : ℕ} {τ ρ ε a L R : ℝ}

variable [Fintype I] [DecidableEq I] {Q : ℝ → Key I b → ℝ}
    {P : ℝ → Key (Key I b) d → ℝ}

theorem lifted_zero_limit {H : Arrays (Key I b) d} {hd : 1 ≤ d}
    (hc : (0,H) ∈ admissible I b hd ρ)
    (hf : reduce s (ordinary (Q 0)) = 0) (ht : t ≤ s) :
    Square.read (lowered hd ρ H) (Q 0) t = 0 := by
  funext y
  have he (i : Fin t) : Consistent 0 ((lowered hd ρ H).col (y i)) := hc (y i)
  have hb := bounded_mixChain _ (fun i => (he i).at_zero)
  exact dot_zero (central_mixChain _ (fun i => (he i).1))
    (fun a ha l => (hb a ha l).trans ht) hf

theorem lift_tube (hd : 1 ≤ d) (hρ : ρ ≠ 0)
    (hQ : Continuous Q) (hf : reduce s (ordinary (Q 0)) = 0)
    (hε : 0 < ε) (ht : t ≤ s)
    (he : ∀ τ (x : Fin t → I → ℝ), Jet.eval (∑ i, ρ • liftPoint b (x i)) ⬝ᵥ P τ =
      Jet.eval (∑ i, x i) ⬝ᵥ Q τ) :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ H : Op (Key I b) d, Moment.Contractive H →
      (∀ i, H.col i ∈ positive (lifted I b ρ τ) ∅) →
      en (Square.read H (P τ) t) < ε^2 := by
  let V : Set (ℝ × Arrays (Key I b) d) := (admissible I b hd ρ)ᶜ ∪
    {p | en (Square.read (lowered hd ρ p.2) (Q p.1) t) < ε^2}
  have hv : IsOpen V := (admissible_closed I b hd ρ).isOpen_compl.union
    (isOpen_lt (lowered_cont hd ρ hQ _) continuous_const)

  have hh : ({0} : Set ℝ) ×ˢ boxes (Key I b) d ⊆ V := by
    rintro ⟨τ,H⟩ ⟨hτ,_⟩
    obtain rfl : τ = 0 := hτ
    by_cases hu : (0,H) ∈ admissible I b hd ρ
    · right
      change en (Square.read (lowered hd ρ H) (Q 0) t) < ε^2
      rw [lifted_zero_limit hu hf ht,en,zero_dotProduct]
      exact sq_pos_of_pos hε
    exact Or.inl hu
  obtain ⟨U,W,hU,_,hu,hw,hs⟩ := generalized_tube_lemma isCompact_singleton
    (boxes_compact (Key I b) d) hv hh
  filter_upwards [hU.mem_nhds (hu (Set.mem_singleton (0:ℝ)))] with τ hτ
  intro H hH hpos
  have ht' : (τ,fun a i => H a i) ∈ V := hs ⟨hτ,hw (box_member hH)⟩
  have ha : (τ,fun a i => H a i) ∈ admissible I b hd ρ :=
    fun i => compatible (lower_mem hd hρ ((mem_positive _ _).mp (hpos i)).1)
  rw [lifted_read hd hρ _ _ (he τ) H hpos]
  exact ht'.resolve_left (fun h => h ha)

theorem lift_all (hd : 1 ≤ d) (hρ : ρ ≠ 0)
    (hQ : Continuous Q) (hf : reduce s (ordinary (Q 0)) = 0)
    (hε : 0 < ε)
    (he : ∀ τ (t : ℕ), t ≤ s → ∀ x : Fin t → I → ℝ,
      Jet.eval (∑ i, ρ • liftPoint b (x i)) ⬝ᵥ P τ = Jet.eval (∑ i, x i) ⬝ᵥ Q τ) :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ t ≤ s, ∀ H : Op (Key I b) d, Moment.Contractive H →
      (∀ i, H.col i ∈ positive (lifted I b ρ τ) ∅) →
      en (Square.read H (P τ) t) < ε^2 :=
  (eventually_all_finite (Set.finite_Iic s)).mpr
    (fun t ht => lift_tube hd hρ hQ hf hε ht (fun τ => he τ t ht))

end LogRank.NilTest
