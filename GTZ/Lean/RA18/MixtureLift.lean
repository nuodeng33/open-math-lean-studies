module

public import RA18.MixtureTable
public import StructureCompetition.MomentComparison.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Lift an arbitrary table of row tests to a closed, spanning cone of real rays. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Mixture
open Matrix Finset Decoder
open scoped Classical
variable {n r : ℕ} {V : Frame n r} {w : Fin n → ℝ}


open StructureCompetition.MomentComparison

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Option (Fin n))

/-- The added coordinate records the square root of the projected energy. -/
def lift (V : Frame n r) (F : Table n r) (J : Choice n r) : Ambient n :=
  WithLp.toLp 2 (fun i => Option.elim i (Real.sqrt (energy V F J)) (F.f J))

def slack (i : Fin n) : Ambient n := EuclideanSpace.single (some i) 1

def rays (V : Frame n r) (F : Table n r) : Set (Ambient n) :=
  (⋃ J, (Submodule.span ℝ {lift V F J} : Set (Ambient n))) ∪
    ⋃ i : Fin n, (Submodule.span ℝ {slack i} : Set (Ambient n))

variable {F : Table n r} {x : Ambient n}

theorem lift_none (J : Choice n r) : (lift V F J none) ^ 2 = energy V F J :=
  Real.sq_sqrt (sq_nonnegative _)

theorem lift_some (J : Choice n r) (i : Fin n) : lift V F J (some i) = F.f J i := rfl

theorem slack_some (i j : Fin n) : slack i (some j) = if j = i then 1 else 0 := by
  simp [slack,PiLp.single_apply]

theorem slack_none (i : Fin n) : slack i none = 0 := by
  simp [slack]

theorem mem_rays : x ∈ rays V F ↔
    (∃ J, ∃ a : ℝ, a • lift V F J = x) ∨ (∃ i, ∃ a : ℝ, a • slack i = x) := by
  simp only [rays,Set.mem_union,Set.mem_iUnion,SetLike.mem_coe,Submodule.mem_span_singleton]

theorem lift_mem (J : Choice n r) : lift V F J ∈ rays V F :=
  mem_rays.mpr (Or.inl ⟨J,(1 : ℝ),one_smul _ _⟩)

theorem slack_mem (i : Fin n) : slack i ∈ rays V F :=
  mem_rays.mpr (Or.inr ⟨i,1,one_smul _ _⟩)

theorem sum_eval {κ : Type} (S : Finset κ) (u : κ → Ambient n) (j : Option (Fin n)) :
    (∑ i ∈ S, u i) j = ∑ i ∈ S, u i j := by
  let L : Ambient n →ₗ[ℝ] ℝ :=
    { toFun := fun v => v j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact map_sum L u S

theorem zero_mem_span (hx : x none = 0) : x ∈ Submodule.span ℝ (rays V F) := by
  have he : x = ∑ i : Fin n, x (some i) • slack i := by
    ext j
    cases j with
    | none => simp [sum_eval,slack_none,hx]
    | some j => simp [sum_eval,slack_some]
  rw [he]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (slack_mem i))

theorem spans (J : Choice n r) (h : 0 < energy V F J) :
    Submodule.span ℝ (rays V F) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let t := (x none) / (lift V F J none)
  have hz : lift V F J none ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have hc : (x - t • lift V F J) none = 0 := by
    change x none - t * lift V F J none = 0
    unfold t
    rw [sub_eq_zero,div_mul_cancel₀ _ hz]
  have hi := zero_mem_span (V := V) (F := F) hc
  simpa only [sub_add_cancel] using Submodule.add_mem _ hi
    (Submodule.smul_mem _ t (Submodule.subset_span (lift_mem J)))

def family (J : Choice n r) (h : 0 < energy V F J) : Cone (Ambient n) where
  carrier := rays V F
  closed := by
    exact (isClosed_iUnion_of_finite fun J =>
      (Submodule.span ℝ {lift V F J}).isClosed_of_finiteDimensional).union
      (isClosed_iUnion_of_finite fun i : Fin n => (Submodule.span ℝ {slack i}).isClosed_of_finiteDimensional)
  smul a x hx := by
    rcases mem_rays.mp hx with ⟨J,b,rfl⟩|⟨i,b,rfl⟩
    · exact mem_rays.mpr (Or.inl ⟨J,a*b,mul_smul _ _ _⟩)
    exact mem_rays.mpr (Or.inr ⟨i,a*b,mul_smul _ _ _⟩)
  spans := spans J h

end RA18.Weight.Mixture
