module

public import RankCompetition.TR05.JetTerminalFlexSpare
public import RankCompetition.TR05.JetTerminalNetSpace
public import RankCompetition.TR05.JetTerminalNetTogether

/-!
An intersection of last-row spaces over every admissible choice of the passive blocks.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
namespace Net
variable [Fintype I] {D : Net I} {i : I}

def Contains (z : Seed A B) (n : ℕ) (P : Finset A) :=
  ∀ x ∈ P, basisPoint x ∈ Submodule.span ℝ (dx z '' (Set.Iio n))

/-- Data retained when the remaining radial blocks are varied. -/
structure Fixed (D : Net I) (i : I) (w v : Seed A B) (Y : ↥(D.inputs i) → ℕ → B)
    (Q : ↥(D.F i) → Finset A) [DecidableEq A] [Fintype A] (z : I → Seed A B) : Prop where
  source : z i = w
  target : z (D.f i) = v
  readY : ∀ s : ↥(D.inputs i), ∀ p < D.n s.val, dy (z s.val) p = basisPoint (Y s p)
  held : ∀ t : ↥(D.F i), Contains (z t.val) (D.n t.val) (Q t)ᶜ

variable [Fintype A] [DecidableEq A] {Q : ↥(D.F i) → Finset A} {w v : Seed A B}
    {Y : ↥(D.inputs i) → ℕ → B} {z : I → Seed A B}

theorem Fixed.ticket (f : D.Fixed i w v Y Q z) (a : ℕ) (t : ↥(D.F i)) (x : A)
    (hx : x∉Q t) (q : Fin (D.n i)) :
    (pad t (unitCell x q),0) ∈ D.extra i a z := by
  let J : (A → ℝ) →ₗ[ℝ] Aux A (D.n i) :=
    ⟨⟨fun g => outer g (basisPoint q),fun g k => by ext; simp [outer,add_mul]⟩,
        fun c g => by ext; simp [outer,mul_assoc]⟩
  let L := (spreadCol t (D.n i) B).comp J
  have h₀ : Submodule.span ℝ (dx (z t.val) '' Set.Iio (D.n t.val)) ≤
      (D.extra i a z).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    have he := (D.extra_read i a z).core.ticket t p hp q
    rw [mask_left] at he
    exact he
  rw [← at_cell]
  exact h₀ (f.held t x (mem_compl.mpr hx))

variable (D i)

def frozen (a : ℕ) (w v : Seed A B) (Y : ↥(D.inputs i) → ℕ → B)
    (Q : ↥(D.F i) → Finset A) : Space A B where
  carrier := {x | ∀ z, D.Fixed i w v Y Q z → x ∈ back (D.extra i a z)}
  zero_mem' := fun _ _ => Submodule.zero_mem _
  add_mem' := fun hx hy z h => (back (D.extra i a z)).add_mem (hx z h) (hy z h)
  smul_mem' := fun c _ hx z h => (back (D.extra i a z)).smul_mem c (hx z h)

theorem frozen_ownX (a : ℕ) (p : ℕ) (hp : p<D.n (D.f i)) (u : B → ℝ) :
    outer (dx v p) u ∈ D.frozen i a w v Y Q := by
  intro z hz
  rw [← hz.target]
  exact (D.extra_read i a _).ownX p hp u

theorem frozen_ownY (a : ℕ) (p : ℕ) (hp : p<D.n (D.f i)) (u : A → ℝ) :
    outer u (dy v p) ∈ D.frozen i a w v Y Q := by
  intro z hz
  rw [← hz.target]
  exact (D.extra_read i a _).ownY p hp u

theorem frozen_spread (a : ℕ) (s : ↥(D.inputs i)) (p : ℕ) (hp : p<D.n s.val) (u : A → ℝ) :
    outer u (basisPoint (Y s p)) ∈ D.frozen i a w v Y Q := by
  intro z hz
  rw [← hz.readY s p hp]
  exact (D.extra_read i a _).spread s.val s.property p hp u

end Net

end Terminal

end RankCompetition.TR05.Jet
