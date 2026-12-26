module

public import TensorFrontiers.TR10.Cubic.Verify.Incidence
public import TensorFrontiers.TR10.Cubic.Verify.Balance
public import TensorFrontiers.TR10.Cubic.Graph
public import TensorFrontiers.TR10.Cubic.Normalize.Deletion
public import TensorFrontiers.TR10.Cubic.Normalize
public import TensorFrontiers.TR10.Cubic.Upper.Check.Bundle
public import TensorFrontiers.TR10.Cubic.Local.Certificate

/-! From verified finite constraints to the five distinguished interpolation charts. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Verify

open Normalize
open Upper.Check (tag group vertex θ)

variable {n m : ℕ}

def hood (p : Fin m → Fin n → ℂ) (i : Fin n) :=
  univ.filter (shares p i)

def ordinary (p : Fin m → Fin n → ℂ) (i : Fin n) :=
  (hood p i).filter fun j => 12 ≤ j.val

theorem hood_iff {p : Fin m → Fin n → ℂ} {i j} :
    j ∈ hood p i ↔ shares p i j := by simp [hood]

theorem layer_iff {p : Fin m → Fin n → ℂ} {t i} :
    t ∈ layer p i ↔ p t i ≠ 0 := by simp [layer]

/-- The data here have no approximation or asymptotic hypotheses. -/
structure Witness (n m : ℕ) where
  large : 12 ≤ n
  F : Fin m → Fin 4 → Fin n
  p : Fin m → Fin n → ℂ
  c : Fin m → ℂ
  f : Upper.Check.Edges n
  b : Upper.Check.Edges n
  near : Upper.Check.Near n
  signed : Upper.Circuits θ F p c
  tetra : Tetra p (space n)
  balance : Balanced p c
  dual : DualData p
  pair : Paired p
  connected : Connected p
  facts : ∀ i : Fin n, i.val < 132 → Graph.PatchFacts p i (layer p i) (hood p i)
  cochain : ∀ u, Upper.Check.valid F f b near u = true
  cup : (∑ u, Upper.Check.cupTerm F f u) ≠ 0
  periods : ∀ i : Fin 12, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6 →
    (∑ u, Upper.Check.periodTerm F f i u) ≠ 0

namespace Witness

variable (w : Witness n m)

theorem exactSquares : SquareExact w.p w.c :=
  square_exact w.tetra w.dual w.signed.nonzero w.balance

theorem zero : cubes w.c w.p = 0 := w.tetra.cubic w.balance

theorem span : Upper.FullKernel θ w.p := fullKernel w.signed w.tetra w.dual.all

def data : Upper.Data (Fin n) (Fin m) (Fin 4) :=
  Upper.Check.build w.large w.signed w.zero w.span w.cochain

theorem geometry [NeZero m] : Rigid w.data.T (embed w.p) w.c :=
  tetra_rigid w.tetra w.signed.nonzero w.balance w.connected w.exactSquares w.data.supported

theorem off (i : Fin n) :
    VanishesOff w.p w.c (fun t => w.data.A t i) (hood w.p i) := by
  intro j hj k
  change tri w.c w.data.A w.p w.p i j k = 0
  refine (w.data.symmetry i j k).trans ?_
  change tri w.c w.data.A w.p w.p k j i = 0
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases hi : w.p t i = 0
  · rw [hi,mul_zero]
  have he : w.p t j = 0 := not_not.mp fun h =>
    hj (hood_iff.mpr ⟨t,hi,h⟩)
  rw [he,mul_zero,zero_mul]

theorem near_of_share {i j : Fin n} {a : Fin 4} (hi : tag i = some a)
    (hs : shares w.p i j) : w.near j = some a := by
  obtain ⟨t,ht,hj⟩ := hs
  obtain ⟨u,rfl⟩ := Upper.Check.support w.signed ht
  obtain ⟨v,rfl⟩ := Upper.Check.support w.signed hj
  exact (Upper.Check.row_ok (w.cochain t)).neighbor hi v

theorem regular (i : Fin n) (hi : 12 ≤ i.val) (hl : i.val < 132) :
    Nonempty (Local.Chart (embed w.p) w.c (.inl i) 0) := by
  have h := w.facts i hl
  exact ⟨extendedChart w.tetra w.signed.nonzero w.balance w.exactSquares
    (patch_of_graph w.tetra w.dual w.pair (N := hood w.p i) (B := hood w.p i)
      (fun _ => layer_iff) (fun _ => hood_iff) (by simp) h.size h.count h.external
      (h.ordinary hi))⟩

def corner (i : Fin 12) := vertex w.large i 0

theorem core_lt (i : Fin 12) : (w.corner i).val < 12 := by
  simp only [corner,vertex,Upper.Check.corners,group,Upper.Check.offset]
  omega

theorem core_group (i : Fin 12) (d : ℕ) :
    (vertex w.large i d).val / 3 = (w.corner i).val / 3 := by
  simp only [corner,vertex,Upper.Check.corners,group,Upper.Check.offset]
  omega

def At (i : Fin 12) := fun t => w.data.A t (w.corner i)

def chosen (i : Fin 12) := i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6

theorem special (i : Fin 12) (hi : chosen i) :
    Patch w.p w.c (w.corner i) (w.At i) (layer w.p (w.corner i)) (hood w.p (w.corner i))
      (ordinary w.p (w.corner i)) := by
  have h := w.facts (w.corner i) ((w.core_lt i).trans (by decide))
  apply patch_of_graph w.tetra w.dual w.pair (fun _ => layer_iff) (fun _ => hood_iff)
    (h.omitted (w.core_lt i) (fun _ h₁ h₂ => mem_filter.mpr ⟨h₁,h₂⟩)) h.size h.count h.external
  apply h.special (w.core_group i 1) (w.core_group i 2)
    (Upper.Check.vertex_ne _ i (by decide) (by decide) (by decide))
    (Upper.Check.vertex_ne _ i (by decide) (by decide) (by decide))
    (Upper.Check.vertex_ne _ i (by decide) (by decide) (by decide)) (w.off _)
  exact Upper.Check.ring_square w.large w.signed w.zero w.span w.cochain i (w.periods i hi)

def mark (i : Fin 12) (hi : chosen i) : Local.Mark (embed w.p) w.c where
  i := .inl (w.corner i)
  A := w.At i
  C := extendedChart w.tetra w.signed.nonzero w.balance w.exactSquares (w.special i hi)
  regular := by
    intro l hl
    change l ∈ (ordinary w.p (w.corner i)).image Sum.inl at hl
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hs,ho⟩ := mem_filter.mp hj
    exact w.regular j ho ((w.facts _ ((w.core_lt i).trans (by decide))).zone (w.core_lt i) j hs)

end Witness
end TensorFrontiers.TR10.Cubic.Verify
