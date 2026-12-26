module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Order.Preorder.Finite

/-! Invariant Lagrangians for endomorphisms self-adjoint with respect to a skew form. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module
open LinearMap (BilinForm)

namespace TensorFrontiers.TR19.Small.Skew

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A : BilinForm K V} {T : Module.End K V} {W U : Submodule K V}

def Stable (T : Module.End K V) (W : Submodule K V) : Prop :=
  ∀ x ∈ W, T x ∈ W

def Cyclic (T : Module.End K V) (x : V) : Submodule K V :=
  Submodule.span K (Set.range fun n : ℕ => (T ^ n) x)

theorem cyclic_mem (T : Module.End K V) (x : V) : x ∈ Cyclic T x :=
  Submodule.subset_span ⟨0,by simp⟩

theorem cyclic_stable (T : Module.End K V) (x : V) : Stable T (Cyclic T x) := by
  have h : Cyclic T x ≤ (Cyclic T x).comap T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n,rfl⟩
    change T ((T ^ n) x) ∈ Cyclic T x
    exact Submodule.subset_span ⟨n+1,by simp only [pow_succ', mul_apply_eq_comp]⟩
  exact fun _ hx => h hx

theorem Stable.cyclic_le (h : Stable T W) {x : V} (hx : x ∈ W) : Cyclic T x ≤ W := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨n,rfl⟩
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    change (T ^ (n+1)) x ∈ W
    rw [pow_succ', mul_apply_eq_comp]
    exact h _ ih

theorem Stable.sup (h : Stable T W) (k : Stable T U) : Stable T (W ⊔ U) := by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,h y hy,_,k z hz,rfl⟩

theorem Stable.orthogonal (h : Stable T W) (ht : ∀ x y, A (T x) y = A x (T y)) :
    Stable T (A.orthogonal W) := by
  intro x hx
  apply BilinForm.mem_orthogonal_iff.mpr
  intro y hy
  rw [← ht]
  exact BilinForm.mem_orthogonal_iff.mp hx _ (h y hy)

theorem transfer (ht : ∀ x y, A (T x) y = A x (T y)) (n : ℕ) (x y : V) :
    A ((T ^ n) x) y = A x ((T ^ n) y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ht, ih, ← mul_apply_eq_comp (T ^ n) T y,
      ← pow_succ, pow_succ']

/-- Every cyclic subspace of a self-adjoint endomorphism for a skew form is isotropic. -/
theorem cyclic_isotropic [NeZero (2 : K)] (ha : ∀ x y, A x y = -A y x)
    (ht : ∀ x y, A (T x) y = A x (T y)) (x : V) :
    Cyclic T x ≤ A.orthogonal (Cyclic T x) := by
  have hz (n : ℕ) : A x ((T ^ n) x) = 0 := by
    have he := (ha x ((T ^ n) x)).trans (congrArg Neg.neg (transfer ht n x x))
    have hn : 2 * A x ((T ^ n) x) = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp he
    exact (mul_eq_zero.mp hn).resolve_left (NeZero.ne _)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨n,rfl⟩
  change (T ^ n) x ∈ A.orthogonal (Cyclic T x)
  have hk : Cyclic T x ≤ LinearMap.ker (A ((T ^ n) x)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m,rfl⟩
    change A ((T ^ n) x) ((T ^ m) x) = 0
    rw [transfer ht, ← mul_apply_eq_comp (T ^ n) (T ^ m) x, ← pow_add]
    exact hz _
  apply BilinForm.mem_orthogonal_iff.mpr
  intro y hy
  rw [ha, show A ((T ^ n) x) y = 0 from hk hy, neg_zero]

theorem isotropic_sup (ha : ∀ x y, A x y = -A y x)
    (hw : W ≤ A.orthogonal W) (hu : U ≤ A.orthogonal U)
    (hc : U ≤ A.orthogonal W) : W ⊔ U ≤ A.orthogonal (W ⊔ U) := by
  intro x hx
  obtain ⟨w,hw',u,hu',rfl⟩ := Submodule.mem_sup.mp hx
  apply BilinForm.mem_orthogonal_iff.mpr
  intro y hy
  obtain ⟨v,hv,t,ht,rfl⟩ := Submodule.mem_sup.mp hy
  have hww : A v w = 0 := BilinForm.mem_orthogonal_iff.mp (hw hw') _ hv
  have hwu : A v u = 0 := BilinForm.mem_orthogonal_iff.mp (hc hu') _ hv
  have huw : A t w = 0 := by
    rw [ha, BilinForm.mem_orthogonal_iff.mp (hc ht) _ hw', neg_zero]
  have huu : A t u = 0 := BilinForm.mem_orthogonal_iff.mp (hu hu') _ ht
  simp only [map_add, LinearMap.add_apply, hww, hwu, huw, huu, add_zero]

variable [FiniteDimensional K V] [NeZero (2 : K)]

/-- A maximal invariant isotropic subspace equals its orthogonal complement.
Enlarging by the cyclic span of a vector in the complement preserves both
invariance and isotropy. -/
theorem invariant_lagrangian (ha : ∀ x y, A x y = -A y x)
    (ht : ∀ x y, A (T x) y = A x (T y)) :
    ∃ W : Submodule K V, Stable T W ∧ A.orthogonal W = W := by
  let S : Set (Submodule K V) := {W | Stable T W ∧ W ≤ A.orthogonal W}
  let size : Submodule K V → ℕ := fun W => finrank K W
  have hs : S.Nonempty := by
    refine ⟨⊥,?_,bot_le⟩
    intro x hx
    have hx0 : x = 0 := by simpa using hx
    rw [hx0, map_zero]
    exact Submodule.zero_mem _
  have hf : (size '' S).Finite := by
    apply (Finset.range (finrank K V + 1)).finite_toSet.subset
    rintro _ ⟨U,_,rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le U.finrank_le)
  obtain ⟨W, hw, hmax⟩ := Set.Finite.exists_maximalFor' size S hf hs
  obtain ⟨hw,hi⟩ := (show Stable T W ∧ W ≤ A.orthogonal W from hw)
  refine ⟨W,hw,le_antisymm ?_ hi⟩
  intro x hx
  have hc := Stable.cyclic_le (Stable.orthogonal hw ht) hx
  have hS : W ⊔ Cyclic T x ∈ S :=
    ⟨hw.sup (cyclic_stable T x), isotropic_sup ha hi (cyclic_isotropic ha ht x) hc⟩
  have hl : W ≤ W ⊔ Cyclic T x := le_sup_left
  have he := Submodule.eq_of_le_of_finrank_le hl (hmax hS (Submodule.finrank_mono hl))
  exact (show Cyclic T x ≤ W by rw [he]; exact le_sup_right) (cyclic_mem T x)

theorem half_dimension (ha : ∀ x y, A x y = -A y x)
    (hn : A.Nondegenerate) (ht : ∀ x y, A (T x) y = A x (T y)) :
    ∃ W : Submodule K V, Stable T W ∧ finrank K W + finrank K W = finrank K V := by
  obtain ⟨W, hw, he⟩ := invariant_lagrangian ha ht
  refine ⟨W,hw,?_⟩
  have hr := BilinForm.finrank_orthogonal hn W
  rw [he] at hr
  have hle := W.finrank_le
  omega

end TensorFrontiers.TR19.Small.Skew
