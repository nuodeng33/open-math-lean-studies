module

public import RankCompetition.TR05.JetTerminalFlexData
public import RankCompetition.TR05.JetTerminalNetView

/-!
Separate the outgoing primary slots from the primary inputs to the final receiver.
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
variable (D : Net I) (i : I)

def mask (z : I → Seed A B) (s : I) : Seed A B :=
  if s=i then z s else (( (z s).1.1, 0),0)

theorem mask_self (z : I → Seed A B) : mask i z i = z i := by simp [mask]

theorem mask_left (z : I → Seed A B) (s : I) (p : ℕ) : dx (mask i z s) p = dx (z s) p := by
  unfold mask
  split <;> rfl

def clear : (I → Seed A B) →ₗ[ℝ] (I → Seed A B) where
  toFun := mask i
  map_add' := by intro x y; funext s; by_cases h : s=i <;> simp [mask,h]
  map_smul' := by intro c x; funext s; by_cases h : s=i <;> simp [mask,h]

variable [Fintype I]

structure Read (z : I → Seed A B) (M : D.Room i A B) : Prop where
  core : D.View i (mask i z) M
  ownX : ∀ p < D.n (D.f i), ∀ t, (0,outer (dx (z (D.f i)) p) t) ∈ M
  ownY : ∀ p < D.n (D.f i), ∀ t, (0,outer t (dy (z (D.f i)) p)) ∈ M
  spread : ∀ s ∈ D.inputs i, ∀ p < D.n s, ∀ t, (0,outer t (dy (z s) p)) ∈ M
  radial : ∀ s, ∀ p < D.n s, (0,line (z s) p) ∈ M

def frame (z : I → Seed A B) : D.Room i A B where
  carrier := {x | ∀ M, D.Read i z M → x ∈ M}
  zero_mem' := fun M _ => M.zero_mem
  add_mem' := fun hx hy M h => M.add_mem (hx M h) (hy M h)
  smul_mem' := fun c _ hx M h => M.smul_mem c (hx M h)

omit [Fintype I] in
theorem View.enlarge {D : Net I} {i : I} {z : I → Seed A B} {M M' : D.Room i A B}
    (h : D.View i z M) (hle : M≤M') : D.View i z M' :=
  ⟨fun p hp t => hle (h.ownX p hp t),fun p hp t => hle (h.ownY p hp t),
    fun s hs p hp t => hle (h.spread s hs p hp t),fun s p hp => hle (h.radial s p hp),
    fun s p hp q => hle (h.ticket s p hp q),fun s p hp => hle (h.initial s p hp),
    fun p q hp => hle (h.whole p q hp),fun p q t hp hq => hle (h.cut p q t hp hq)⟩

theorem embedded (z : I → Seed A B) : D.test i (mask i z) ≤ D.frame i z :=
  fun _ hx M h => hx M h.core

theorem basic (z : I → Seed A B) : D.Read i z (D.frame i z) where
  core := (D.base i _).enlarge (D.embedded i z)
  ownX := fun p hp t _ h => h.ownX p hp t
  ownY := fun p hp t _ h => h.ownY p hp t
  spread := fun s hs p hp t _ h => h.spread s hs p hp t
  radial := fun s p hp _ h => h.radial s p hp

end Net

end Terminal

end RankCompetition.TR05.Jet
