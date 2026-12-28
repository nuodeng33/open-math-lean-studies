module

public import StructureCompetition.PencilSelection.Dilation

/-!
# Dilation preserves the four-product prefix and its old readouts

ONE-DIRECTION.md §1. Each prefix coordinate has its own weight. The
residual has weight five. Constants in a linear readout are free and
are scaled with its assigned weight.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def scaledPrefix (r : ℝ) (P : Prefix) : Prefix :=
  ⟨r^2*P.d,r^3*P.e,r^2*P.h6,r^3*P.h5,r^4*P.h4,r^5*P.h3,r^6*P.h2,r^7*P.h1⟩

variable {r : ℝ} {m n : ℕ} {V W : Reg} {p q : ℝ[X]}

theorem scaled_residue (r : ℝ) (P : Prefix) : (scaledPrefix r P).h = r^5*P.h := by
  simp only [Prefix.h,Prefix.u,Prefix.v,scaledPrefix]
  ring

theorem scaled_quartic (hr : r ≠ 0) (P : Prefix) :
    dilate r 4 P.L = (scaledPrefix r P).L := by
  simp only [Prefix.L,quartic,scaledPrefix,dilate_add]
  rw [dilate_pow hr,dilate_monomial hr (by decide : 2 ≤ 4),
    show C P.e*X = C P.e*X^1 by rw [pow_one],
    dilate_monomial hr (by decide : 1 ≤ 4),pow_one X]

theorem scaled_octic (hr : r ≠ 0) (P : Prefix) :
    dilate r 8 P.H = (scaledPrefix r P).H := by
  simp only [Prefix.H,scaledPrefix,dilate_add]
  rw [dilate_pow hr,dilate_monomial hr (by decide : 6 ≤ 8),
    dilate_monomial hr (by decide : 5 ≤ 8),dilate_monomial hr (by decide : 4 ≤ 8),
    dilate_monomial hr (by decide : 3 ≤ 8),dilate_monomial hr (by decide : 2 ≤ 8),
    show C P.h1*X = C P.h1*X^1 by rw [pow_one],
    dilate_monomial hr (by decide : 1 ≤ 8),pow_one X]

theorem scaled_twelve (hr : r ≠ 0) (P : Prefix) :
    dilate r 12 P.T = (scaledPrefix r P).T := by
  rw [Prefix.T,show 12=8+4 from rfl,dilate_mul,scaled_octic hr,scaled_quartic hr]
  rfl

theorem scaled_column (hs : ∀ f ∈ V, dilate r n f ∈ W)
    (hm : m ≤ n) (he : dilate r m p = q) :
    ∀ f ∈ augment V p, dilate r n f ∈ augment W q := by
  intro f hf
  obtain ⟨u,hu,b,rfl⟩ := mem_augment.mp hf
  rw [dilate_add,smul_eq_C_mul,dilate_offset hm,he]
  exact (augment W q).add_mem (old_mem (hs _ hu)) (mul_C_mem _ (new_mem _ _))

theorem scaled_early (hr : r ≠ 0) (hn : 4 ≤ n) :
    ∀ f ∈ early, dilate r n f ∈ early := by
  apply scaled_column _ hn (dilate_pow hr 4)
  apply scaled_column _ (by omega : 2 ≤ n) (dilate_pow hr 2)
  apply scaled_column _ (by omega : 1 ≤ n) (by simpa using dilate_pow hr 1)
  intro f hf
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hf
  rw [smul_eq_C_mul,dilate_offset (Nat.zero_le n),show dilate r 0 1=1 by
    simpa using dilate_pow hr 0]
  exact mul_C_mem _ (mem_span_singleton_self _)

theorem scaled_U (hr : r ≠ 0) (P : Prefix) (hn : 8 ≤ n) :
    ∀ f ∈ P.U, dilate r n f ∈ (scaledPrefix r P).U :=
  scaled_column (scaled_early hr (by omega)) hn (scaled_octic hr P)

theorem scaled_V (hr : r ≠ 0) (P : Prefix) (hn : 12 ≤ n) :
    ∀ f ∈ P.V, dilate r n f ∈ (scaledPrefix r P).V :=
  scaled_column (scaled_U hr P (by omega)) hn (scaled_twelve hr P)

end
end StructureCompetition.PencilSelection
