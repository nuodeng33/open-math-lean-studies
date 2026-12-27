module

public import RA18.ExcessData
public import RA18.JointLocal
public import RA18.SparseSupport
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A sparse positive combination of contact tests at any minimum, including the endpoint. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Decoder
open Matrix Finset Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {S : Finset ι} {U : Matrix ι (Fin r) ℝ}
    {f c : ι → ℝ}


structure Law (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) where
  hm : Minimum A w
  C : Excess.Chart (tightSets A w) A w
  p : Tests A w → ℝ
  nonneg : ∀ T, 0 ≤ p T
  sq_one : ∀ i, ∑ T, p T * C.F T i ^ 2 = 1

theorem exists_law (hm : Minimum A w) : Nonempty (Law A w) := by
  have h (T : Tests A w) := Excess.make_pair hm.full hm.pos T.val
    (mem_tight.mp T.property).2 (hm.lost _ (mem_tight.mp T.property).1)
  choose F C hh using h
  have fit (T : Tests A w) :=
    (hh T).1.exact_fit (mem_tight.mp T.property).1 hm.full hm.pos
      (mem_tight.mp T.property).2
  choose z hn hz he hi using fit
  obtain ⟨p,hp⟩ := Joint.certificate (z := z) hm (fun T => ⟨hn T,hz T⟩)
  let R : Excess.Chart (tightSets A w) A w :=
    ⟨of F,of C,fun T => (hh T).1.support,fun T => (hh T).1.nz,
      fun T => (hh T).2.1,fun T => (hh T).1.orth,fun T => (hh T).2.2,hi⟩
  refine ⟨⟨hm,R,p,hp.nonneg,?_⟩⟩
  intro i
  apply mul_left_cancel₀ (hm.pos i).ne'
  have hA (T : Tests A w) : w i * (p T * (F T i)^2) =
      w i * (p T * ((A *ᵥ z T) i)^2) +
        p T * Joint.select T.val w i * (A i ⬝ᵥ z T) * (A i ⬝ᵥ z T) := by
    have hx : (A *ᵥ z T) i = A i ⬝ᵥ z T := rfl
    rw [← hx]
    by_cases hmem : i ∈ T.val
    · have hu := congrFun (he T) i
      rw [scaled_apply,hi T i hmem] at hu
      have hv : (A *ᵥ z T) i = Real.sqrt (w i) * F T i := by
        apply mul_left_cancel₀ (Real.sqrt_pos.mpr (hm.pos i)).ne'
        rw [hu,← mul_assoc,Real.mul_self_sqrt (hm.pos i).le]
      simp only [Joint.select,hmem,↓reduceIte,hv]
      ring_nf
      rw [Real.sq_sqrt (hm.pos i).le]
      ring
    rw [(hh T).1.support i hmem]
    simp only [Joint.select,hmem,↓reduceIte]
    ring
  change w i * (∑ T, p T * (F T i)^2) = w i * 1
  rw [mul_sum]
  simp_rw [hA]
  rw [sum_add_distrib,← mul_sum,hp.unit,hp.direction,add_zero]

variable (Q : Law A w)

abbrev paid (T : Tests A w) := Q.C.F T

abbrev projected (T : Tests A w) := Q.C.C T

theorem support (T : Tests A w) : ∀ i ∉ T.val, paid Q T i = 0 := Q.C.support T

theorem orthogonal (T : Tests A w) (x : Fin r → ℝ) :
    ∑ i, (paid Q T i - projected Q T i) * (scaled A w *ᵥ x) i = 0 := Q.C.orth T x

theorem same_energy (T : Tests A w) :
    (∑ i, w i * paid Q T i ^ 2) = sq (projected Q T) := (Q.C.energy T).symm

theorem sparse_law : ∃ (J : Finset (Tests A w)) (p : Tests A w → ℝ),
    J.card ≤ Fintype.card ι ∧
    (∀ T ∈ J, 0 < p T) ∧ ∀ i, ∑ T ∈ J, p T * paid Q T i ^ 2 = 1 := by
  let a := fun (T : Tests A w) (i : ι) => paid Q T i ^ 2
  let L := univ.filter fun T => 0 < Q.p T
  obtain ⟨J,p,_,hp,_,hs,hi⟩ := independent_support a L Q.p
    (fun _ h => (mem_filter.mp h).2)
  refine ⟨J,p,?_,hp,?_⟩
  · have hh : LinearIndependent ℝ (fun T : J => a T.val) := hi
    have hb := hh.fintype_card_le_finrank
    rwa [Fintype.card_coe,Module.finrank_pi] at hb
  intro i
  have he : (∑ T ∈ L, Q.p T • a T) = ∑ T, Q.p T • a T := by
    apply sum_subset (subset_univ _)
    intro T h h'
    have h₀ : Q.p T = 0 := le_antisymm
      (le_of_not_gt fun h₁ => h' (mem_filter.mpr ⟨h,h₁⟩)) (Q.nonneg T)
    rw [h₀,zero_smul]
  have h := congrFun (hs.trans he) i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,a,paid] at h
  exact h.trans (Q.sq_one i)

end RA18.Weight.Decoder
