module

public import RankCompetition.TR05.GroupExtend

/-!
A Segre affine chart is a list of square-free monomials. Only the
empty monomial, the singleton rows, and a single quadratic row are
needed for the two local tests below.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


variable {K Q X : Type*}

/-- Row labels record exactly which free coordinates occur in a product. -/
structure Chart (K Q : Type*) where
  mask : Q → Finset K
  inj : Function.Injective mask
  pivot : Q
  empty : mask pivot = ∅
  site : K → Q
  single : ∀ i, mask (site i) = {i}

namespace Chart

def m (S : Finset K) (x : K → ℝ) := ∏ i ∈ S, x i

def d (S : Finset K) (x y : K → ℝ) := ∑ i ∈ S, y i * m (S.erase i) x

def dd (S : Finset K) (x y z : K → ℝ) :=
  ∑ i ∈ S, y i * d (S.erase i) x z

variable (C : Chart K Q)

def val (x : K → ℝ) (q : Q) := m (C.mask q) x

def der (x : K → ℝ) : (K → ℝ) →ₗ[ℝ] (Q → ℝ) where
  toFun y q := d (C.mask q) x y
  map_add' y z := by ext; simp [d,add_mul,sum_add_distrib]
  map_smul' a y := by ext; simp [d,mul_assoc,mul_sum]

def quad (x y : K → ℝ) (q : Q) := dd (C.mask q) x y y

@[simp] theorem val_pivot (x : K → ℝ) : C.val x C.pivot = 1 := by simp [val,C.empty,m]
@[simp] theorem val_site (x : K → ℝ) (i : K) : C.val x (C.site i) = x i := by
  simp [val,C.single,m]

theorem der_apply (x y : K → ℝ) (q : Q) :
    C.der x y q = d (C.mask q) x y := rfl

@[simp] theorem der_pivot (x y : K → ℝ) : C.der x y C.pivot = 0 := by
  simp [der_apply,C.empty,d]
@[simp] theorem der_site (x y : K → ℝ) (i : K) :
    C.der x y (C.site i) = y i := by simp [der_apply,C.single,d,m]
@[simp] theorem quad_pivot (x y : K → ℝ) : C.quad x y C.pivot = 0 := by
  simp [quad,C.empty,dd]
@[simp] theorem quad_site (x y : K → ℝ) (i : K) : C.quad x y (C.site i) = 0 := by
  simp [quad,C.single,dd,d]
@[simp] theorem quad_zero (x : K → ℝ) : C.quad x 0 = 0 := by
  ext; simp [quad,dd]

variable [AddCommGroup X] [Module ℝ X] {f g : X → K → ℝ}

theorem poly_m (hf : PMap f) (S : Finset K) : IsPoly (fun z => m S (f z)) :=
  poly_product S (z:=fun i z => f z i) fun i _ => hf (LinearMap.proj i)

theorem poly_d (hf : PMap f) (hg : PMap g) (S : Finset K) :
    IsPoly (fun z => d S (f z) (g z)) :=
  IsPoly.sum S (z:=fun i z => g z i * m (S.erase i) (f z)) fun i _ =>
    (hg (LinearMap.proj i)).mul (poly_m hf _)

theorem poly_val [Fintype Q] (hf : PMap f) : PMap (fun z => C.val (f z)) :=
  poly_pi fun _ => poly_m hf _

theorem poly_der [Fintype Q] (hf : PMap f) (hg : PMap g) :
    PMap (fun z => C.der (f z) (g z)) := poly_pi fun _ => poly_d hf hg _

theorem poly_quad [Fintype Q] (hf : PMap f) (hg : PMap g) :
    PMap (fun z => C.quad (f z) (g z)) := by
  apply poly_pi
  intro q
  exact IsPoly.sum (C.mask q) (z:=fun i z => g z i * d ((C.mask q).erase i) (f z) (g z))
    fun i _ => (hg (LinearMap.proj i)).mul (poly_d hf hg _)

theorem d_zero {S : Finset K} (hs : 2 ≤ S.card) (y : K → ℝ) : d S 0 y = 0 := by
  refine sum_eq_zero fun i hi => mul_eq_zero_of_right _ ?_
  obtain ⟨j,hj,hne⟩ := exists_mem_ne (s:=S) hs i
  exact prod_eq_zero (mem_erase.mpr ⟨hne,hj⟩) rfl

theorem dd_one {S : Finset K} (hs : S.card = 2) : dd S 0 1 1 = 2 := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hs
  simp [dd,d,m,hij,hij.symm,one_add_one_eq_two]

/-- Directional derivative at the all-ones point detects membership. -/
theorem d_read (S : Finset K) (i : K) :
    d S 1 (Pi.single i 1) = if i ∈ S then 1 else 0 := by
  simp [d,m,Pi.single_apply]

/-- Evaluating on subsets gives a triangular system with diagonal one. -/
theorem spans [Fintype Q] : Submodule.span ℝ (Set.range C.val) = ⊤ := by
  let P := Submodule.span ℝ (Set.range C.val)
  have H (q : Q) : Pi.single q (1:ℝ) ∈ P := by
    induction q using WellFounded.induction (measure (fun q => (C.mask q).card)).wf with
    | h q ih =>
      let x (i : K) := if i ∈ C.mask q then (1:ℝ) else 0
      let s := univ.filter fun l => C.mask l ⊆ C.mask q
      have he : C.val x = ∑ l ∈ s, Pi.single l (1:ℝ) := by
        ext l
        simp only [val,m,x,prod_ite_zero,prod_const_one,Finset.sum_apply,Pi.single_apply]
        simp [s,subset_iff]
      have hm : C.val x ∈ P := Submodule.subset_span (Set.mem_range_self _)
      rw [he,← add_sum_erase _ _ (show q ∈ s by simp [s])] at hm
      refine (P.add_mem_iff_left (P.sum_mem ?_)).mp hm
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_erase.mp hi
      apply ih i
      exact card_lt_card (ssubset_of_subset_of_ne (mem_filter.mp h₂).2 (C.inj.ne h₁))
  apply Submodule.eq_top_iff'.mpr
  intro y
  have he : y = ∑ i, y i • Pi.single i 1 := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact P.sum_mem (fun i _ => P.smul_mem _ (H i))

end Chart
end RankCompetition.TR05.Group
