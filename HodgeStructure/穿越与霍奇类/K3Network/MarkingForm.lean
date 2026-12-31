import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Algebra.Field.ZMod

namespace K3Marking

open Module LinearMap

abbrev F := ZMod 2

structure Form (X : Type) [AddCommGroup X] [Module F X] where
  b : LinearMap.BilinForm F X
  q : X → F
  sym : ∀ x y, b x y = b y x
  alt : ∀ x, b x x = 0
  polar : ∀ x y, q (x + y) = q x + q y + b x y
  nd : b.Nondegenerate

namespace Form

variable {X : Type} [AddCommGroup X] [Module F X] (Q : Form X)

theorem bits : ∀ a : F, a = 0 ∨ a = 1 := by decide

theorem twice (x : X) : x + x = 0 := by
  calc
    x + x = ((1 : F) + 1) • x := by rw [add_smul, one_smul]
    _ = 0 := by rw [show (1 : F) + 1 = 0 from by decide, zero_smul]

theorem refl : Q.b.IsRefl := by
  intro x y h
  exact (Q.sym y x).trans h

def turn (u : X) : X →ₗ[F] X := LinearMap.id + (Q.b u).smulRight u

theorem turn_apply (u x : X) :
    Q.turn u x = x + Q.b u x • u := rfl

theorem turn_invol (u x : X) : Q.turn u (Q.turn u x) = x := by
  simp only [turn_apply, map_add, map_smul, Q.alt, zero_smul, add_zero, add_assoc, twice]

theorem turn_preserves {u : X} (hu : Q.q u = 1) (x : X) :
    Q.q (Q.turn u x) = Q.q x := by
  rw [turn_apply]
  rcases bits (Q.b u x) with h|h
  · rw [h, zero_smul, add_zero]
  rw [h, one_smul, Q.polar, hu, Q.sym, h, add_assoc, twice, add_zero]

def swing (u : X) (M : Submodule F X) : Submodule F X :=
  M.map (Q.turn u)

theorem mem_swing (u x : X) (M : Submodule F X) :
    x ∈ Q.swing u M ↔ Q.turn u x ∈ M := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [turn_invol]
  · exact fun h => ⟨_, h, Q.turn_invol u x⟩

theorem swing_invol (u : X) (M : Submodule F X) :
    Q.swing u (Q.swing u M) = M := by
  ext x
  rw [mem_swing, mem_swing, turn_invol]

def Singular (M : Submodule F X) : Prop := ∀ x ∈ M, Q.q x = 0

theorem singular_le {M : Submodule F X} (hM : Q.Singular M) :
    M ≤ Q.b.orthogonal M := by
  intro x hx y hy
  have h := Q.polar y x
  rw [hM _ (M.add_mem hy hx), hM _ hy, hM _ hx, zero_add, zero_add] at h
  exact h.symm

variable [FiniteDimensional F X] {d : ℕ}

theorem swing_rank (u : X) (M : Submodule F X) :
    finrank F (Q.swing u M) = finrank F M := by
  refine le_antisymm (Submodule.finrank_map_le _ _) ?_
  have h : finrank F (Q.swing u (Q.swing u M)) ≤ finrank F (Q.swing u M) :=
    Submodule.finrank_map_le _ _
  rwa [swing_invol] at h

theorem singular_bound (hd : finrank F X = 2*d) {M : Submodule F X}
    (hM : Q.Singular M) : finrank F M ≤ d := by
  have h := Submodule.finrank_mono (Q.singular_le hM)
  rw [BilinForm.finrank_orthogonal Q.nd] at h
  omega

def Maximal (d : ℕ) (M : Submodule F X) : Prop := Q.Singular M ∧ finrank F M = d

theorem self_orth (hd : finrank F X = 2*d) {M : Submodule F X}
    (hM : Q.Maximal d M) : Q.b.orthogonal M = M := by
  refine (Submodule.eq_of_le_of_finrank_le (Q.singular_le hM.1) ?_).symm
  rw [BilinForm.finrank_orthogonal Q.nd, hM.2]
  omega

theorem swing_maximal {u : X} (hu : Q.q u = 1) {M : Submodule F X}
    (hM : Q.Maximal d M) : Q.Maximal d (Q.swing u M) := by
  refine ⟨?_, (Q.swing_rank u M).trans hM.2⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (Q.turn_preserves hu x).trans (hM.1 x hx)

theorem ortho_meet (hd : finrank F X = 2*d) {A B : Submodule F X}
    (hA : Q.Maximal d A) (hB : Q.Maximal d B) :
    Q.b.orthogonal (A ⊓ B) = A ⊔ B := by
  have he : Q.b.orthogonal (A ⊔ B) = Q.b.orthogonal A ⊓ Q.b.orthogonal B :=
    Submodule.orthogonalBilin_sup A B
  rw [Q.self_orth hd hA, Q.self_orth hd hB] at he
  rw [← he, BilinForm.orthogonal_orthogonal Q.nd Q.refl]

theorem witness {d : ℕ} (hd : finrank F X = 2*d) (A : Submodule F X)
    (ha : finrank F A ≤ d) (hn : ¬ Q.Maximal d A) :
    ∃ u ∈ Q.b.orthogonal A, Q.q u = 1 := by
  by_contra h
  have hs : Q.Singular (Q.b.orthogonal A) := by
    intro x hx
    exact (bits (Q.q x)).resolve_right fun h1 => h ⟨x,hx,h1⟩
  have hr := Q.singular_bound hd hs
  have z := BilinForm.finrank_orthogonal Q.nd A
  have hm : Q.Maximal d (Q.b.orthogonal A) := ⟨hs,by omega⟩
  have he := Q.self_orth hd hm
  rw [BilinForm.orthogonal_orthogonal Q.nd Q.refl] at he
  exact hn (he.symm ▸ hm)

end Form

end K3Marking
