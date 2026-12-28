module

public import LogRank.LiftCompress
public import LogRank.LiftTube

/-! A continuous compressed family that agrees with the old polynomial on short sums. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {I : Type} {b t : ℕ} {τ ρ ε a L R : ℝ}

structure Packed (I : Type) [Fintype I] [DecidableEq I] (b d s : ℕ) where
  base : ℝ → Key I b → ℝ
  image : ℝ → Key (Key I b) d → ℝ
  size : Fintype.card I + Fintype.card I ≤ b
  length : s + s ≤ d
  slots : 1 ≤ s
  fit : PathFit b (Fintype.card I) univ base
  nil : reduce s (ordinary (base 0)) ^ 2 = 0
  cont : Continuous image
  deg : ∀ t, DegreeLE (image t) s
  zero : ∀ t, image t (empty _ _) = 0
  sums : ∀ τ (t : ℕ), t ≤ s → ∀ x : Fin t → I → ℝ,
    Jet.eval (∑ i, liftPoint b (x i)) ⬝ᵥ image τ = Jet.eval (∑ i, x i) ⬝ᵥ base τ

variable [Fintype I] [DecidableEq I]

theorem packed_exists (hs : 1 ≤ s) (hd : s+s ≤ d) (hi : Fintype.card I = 2^(s-1))
    (hb : Fintype.card I + Fintype.card I ≤ b) : Nonempty (Packed I b d s) := by
  obtain ⟨f,hf,hp⟩ := generate_path (s-1) 2 (by decide) (univ : Finset I)
    (by rw [card_univ,hi]) (d := b) (by omega)
  rw [← hi] at hf
  rw [show s-1+2-1 = s by omega] at hp
  obtain ⟨g,hg,hg',h₀,he⟩ := compress_path hs (by omega : s ≤ d) hf.1 hf.2.2.1
  exact ⟨⟨f,g,hb,hd,hs,hf,hp,hg,hg',h₀,he⟩⟩

variable (P : Packed I b d s)

theorem Packed.node (x : Finset I) (τ : ℝ) :
    Jet.eval (liftPoint b (nodes I τ x)) ⬝ᵥ P.image τ = ∏ i : I, nodes I τ x i := by
  have h := P.sums τ 1 P.slots (fun _ => nodes I τ x)
  simp only [Fin.sum_univ_one] at h
  rw [h]
  apply P.fit.2.2.2
  intro i
  rcases nodes_choice τ x i with h|h <;> rw [h] <;> ring

end LogRank.NilTest
