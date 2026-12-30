import IsoPairs
import IsoFrame
import IsoMukai
import TridentXi
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
Integral tests on the marked lattice. For a fixed partial matching put a left
probe and its dual on each edge, and use f on singletons. Right probes are
not required to be pairwise orthogonal.
-/
namespace Iso
open IsoMukai
variable {I R : Type*} [Fintype I] [LinearOrder I]
  [AddCommGroup R] [Module ℤ R]
  (B : R →ₗ[ℤ] R →ₗ[ℤ] ℤ) (s d : ℤ)

abbrev L (R : Type*) := H ℤ R

def legs (σ : Matching I) (x : I → L R) : ℤ :=
  ∏ i ∈ edges σ, pair B (x i) (x (σ.val i))

def singles (σ : Matching I) (x : I → L R) : ℤ :=
  ∏ i ∈ gaps σ, divH s d (x i)

def diagram (σ : Matching I) (x : I → L R) : ℤ :=
  legs B σ x * singles s d σ x

def crossLeg (σ : Matching I) (i : I) (x : I → L R) (z : L R) : ℤ :=
  legs B σ x * (∏ j ∈ (gaps σ).erase i, divH s d (x j)) * phi B s (x i) z

def corr (x y z : L R) : ℤ :=
  Cross.xi s d (row B x z) (row B y z) (star z)

theorem corr_mul (x y z : L R) :
    s * corr B s d x y z = phi B s x z * divH s d y - divH s d x * phi B s y z :=
  Cross.xi_scaled s d (row B x z) (row B y z) (star z)

def test (σ : Matching I) (a b : ↥(edges σ) → R) (i : I) : L R :=
  if hi : i ∈ edges σ then (0,0,a ⟨i,hi⟩)
  else if hj : σ.val i ∈ edges σ then (0,0,b ⟨σ.val i,hj⟩)
  else (0,1,0)

variable {σ τ : Matching I} {a b : ↥(edges σ) → R}

section Probes
omit [Module ℤ R]

theorem test_of_gap {i : I} (hi : i ∈ gaps σ) : test σ a b i = (0,1,0) := by
  have hn : i ∉ edges σ := fun h => (mem_edges.mp h).ne (mem_gaps.mp hi)
  have hn' : σ.val i ∉ edges σ := (mem_gaps.mp hi) ▸ hn
  simp only [test, dite_eq_right hn, dite_eq_right hn']

theorem test_left {i : I} (hi : i ∈ edges σ) :
    test σ a b i = (0,0,a ⟨i,hi⟩) := dite_eq_left hi

theorem test_right {i : I} (hi : i ∈ edges σ) :
    test σ a b (σ.val i) = (0,0,b ⟨i,hi⟩) := by
  have hn : σ.val i ∉ edges σ := by
    simp only [mem_edges, twice, not_lt]
    exact (mem_edges.mp hi).le
  unfold test
  rw [dite_eq_right hn]
  simp only [twice, dite_eq_left hi]

theorem test_first (i : I) : (test σ a b i).1 = 0 := by
  unfold test
  split_ifs <;> rfl

end Probes

theorem test_left_unique
    (ab : ∀ i k, B (a i) (b k) = if i = k then 1 else 0)
    (aa : ∀ i k, i ≠ k → B (a i) (a k) = 0)
    {i j : I} (hi : i ∈ edges σ) (hne : i ≠ j)
    (hn : pair B (test σ a b i) (test σ a b j) ≠ 0) : σ.val i = j := by
  rw [test_left hi] at hn
  rcases lt_trichotomy j (σ.val j) with hj|hj|hj
  · rw [test_left (mem_edges.mpr hj)] at hn
    simp [pair, aa ⟨i,hi⟩ ⟨j,mem_edges.mpr hj⟩ (fun h => hne (congrArg Subtype.val h))] at hn
  · rw [test_of_gap (mem_gaps.mpr hj)] at hn
    simp [pair] at hn
  · have he : σ.val j ∈ edges σ := mem_edges.mpr (by simpa using hj)
    have hr := test_right (a := a) (b := b) he
    rw [twice] at hr
    rw [hr] at hn
    by_contra h
    have hne' : (⟨i,hi⟩ : ↥(edges σ)) ≠ ⟨σ.val j,he⟩ := by
      intro heq
      have hv : i = σ.val j := congrArg Subtype.val heq
      exact h (by rw [hv,twice])
    simp [pair, ab, hne'] at hn

end Iso
