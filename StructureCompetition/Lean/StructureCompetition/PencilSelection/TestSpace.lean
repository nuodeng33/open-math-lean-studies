module

public import StructureCompetition.PencilSelection.GuardedSphere

/-!
# Finite dimensional spaces of bounded-degree real tests

SEVEN-COMPETITION.md §1. The d-th power of the affine forms consists
of polynomials of degree at most d. In particular the same space can
be used after centering at any target and zooming by any real factor.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection

variable (E : Type*) [AddCommGroup E] [Module ℝ E]

def affineTestMap : ℝ × (E →ₗ[ℝ] ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun p x := p.1 + p.2 x
  map_add' p q := by ext x; change p.1+q.1+(p.2 x+q.2 x) = _; simp;ring
  map_smul' c p := by ext x; simp [mul_add]

def affineTests := LinearMap.range (affineTestMap E)

def testSpace (d : ℕ) := (affineTests E)^d

theorem test_finite [FiniteDimensional ℝ E] (d : ℕ) :
    FiniteDimensional ℝ (testSpace E d) := by
  have hf : (affineTests E).FG := (fg_iff_finiteDimensional _).mpr (by
    unfold affineTests
    infer_instance)
  exact (fg_iff_finiteDimensional _).mp (hf.pow d)

variable {E} {d n : ℕ} {f : E → ℝ}

theorem affine_constant (c : ℝ) : (fun _ : E => c) ∈ affineTests E :=
  ⟨⟨c,0⟩,by ext;simp [affineTestMap]⟩

theorem test_mono (h : n ≤ d) : testSpace E n ≤ testSpace E d := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    intro p hp
    rw [testSpace,pow_succ]
    simpa only [mul_one,testSpace] using mul_mem_mul (ih hp)
      (show (1:E → ℝ) ∈ affineTests E from affine_constant 1)

theorem test_product {g : E → ℝ} (h : f ∈ testSpace E d) (k : g ∈ testSpace E n) :
    f*g ∈ testSpace E (d+n) := by
  rw [testSpace,pow_add]
  exact mul_mem_mul h k

theorem finite_test (h : IsPoly f) : ∃ d, f ∈ testSpace E d := by
  induction h with
  | const c => exact ⟨1,by rw [testSpace,pow_one];exact affine_constant _⟩
  | linear L =>
    refine ⟨1,?_⟩
    rw [testSpace,pow_one]
    exact ⟨⟨0,L⟩,by ext;simp [affineTestMap]⟩
  | add _ _ ih ik =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨n,hn⟩ := ik
    exact ⟨max d n,(testSpace E _).add_mem (test_mono (le_max_left d n) hd)
      (test_mono (le_max_right d n) hn)⟩
  | mul _ _ ih ik =>
    obtain ⟨_,hd⟩ := ih
    obtain ⟨_,hn⟩ := ik
    exact ⟨_,test_product hd hn⟩

theorem test_poly (h : f ∈ testSpace E d) : IsPoly f := by
  induction d generalizing f with
  | zero =>
    rw [testSpace,pow_zero,one_eq_span] at h
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp h
    simpa only [Pi.smul_def,smul_eq_mul,Pi.one_def,mul_one] using
      (show IsPoly (fun _ : E => c) from .const c)
  | succ d ih =>
    rw [testSpace,pow_succ] at h
    refine Submodule.mul_induction_on h (fun p hp q hq => ?_) (fun _ _ hx hy => IsPoly.add hx hy)
    obtain ⟨⟨a,L⟩,rfl⟩ := hq
    exact (ih hp).mul ((IsPoly.const a).add (.linear L))

theorem test_rescale (h : f ∈ testSpace E d) (a : E) (t : ℝ) :
    (fun x => f (a+t • x)) ∈ testSpace E d := by
  induction d generalizing f with
  | zero =>
    rw [testSpace,pow_zero,one_eq_span] at h ⊢
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp h
    exact mem_span_singleton.mpr ⟨c,rfl⟩
  | succ d ih =>
    rw [testSpace,pow_succ] at h ⊢
    refine Submodule.mul_induction_on h (fun p hp q hq => ?_) (fun _ _ hx hy => add_mem hx hy)
    obtain ⟨⟨c,L⟩,rfl⟩ := hq
    have hl : (fun x => c+L (a+t • x)) ∈ affineTests E :=
      ⟨⟨c+L a,t • L⟩,by ext;simp [affineTestMap,add_assoc]⟩
    exact mul_mem_mul (ih hp) hl

end
end StructureCompetition.PencilSelection
