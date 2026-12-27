module

public import RA18.MixtureLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! An exact correlation-matrix test in the second-moment cone of Chapter 10. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Mixture
open Matrix Finset Decoder
open scoped Classical
variable {n r : ℕ} {V : Frame n r} {w : Fin n → ℝ}


open StructureCompetition.MomentComparison
open scoped RealInnerProductSpace
variable {F : Table n r}

/-- These diagonal entries are linear functionals on the book's symmetric-operator space. -/
def read (i : Option (Fin n)) : Sym (Ambient n) →ₗ[ℝ] ℝ :=
  observe (outer (EuclideanSpace.single i 1))

theorem read_atom (i : Option (Fin n)) (x : Ambient n) :
    read i (atom x) = x i ^ 2 := by
  rw [read,observe_atom,quad_outer,EuclideanSpace.inner_single_left]
  simp

/-- Membership in the true moment cone, with unit diagonal in every coordinate. -/
def Correlation (V : Frame n r) (F : Table n r) : Prop :=
  ∃ K : Cone (Ambient n), K.carrier = rays V F ∧
    ∃ Z ∈ K.moments, ∀ i, read i Z = 1

theorem Short.correlation (h : Short V F) : Correlation V F := by
  obtain ⟨T,p,_,hp,he,hb⟩ := h
  obtain ⟨J,hJ⟩ : ∃ J, 0 < energy V F J := by
    by_contra! hn
    have hz (J) : energy V F J = 0 := le_antisymm (hn J) (sq_nonnegative _)
    simp [hz] at he
  let K := family J hJ
  let a (i) := 1 - ∑ S ∈ T, p S * F.f S i ^ 2
  let Z : Sym (Ambient n) := (∑ S ∈ T, p S • atom (lift V F S)) +
    ∑ i, a i • atom (slack i)
  refine ⟨K,rfl,Z,K.moments_add ?_ ?_,?_⟩
  · refine Conic.sum T (fun S hS => ?_)
    exact K.moments_scale (K.atom_mem (lift_mem S)) (hp S hS).le
  · refine Conic.sum _ (fun i _ => ?_)
    exact K.moments_scale (K.atom_mem (slack_mem i)) (sub_nonneg.mpr (hb i))
  intro i
  simp only [Z,map_add,map_sum,map_smul,smul_eq_mul,read_atom]
  cases i with
  | none => simp only [lift_none,slack_none,zero_pow (by decide : 2 ≠ 0),mul_zero,
      sum_const_zero,add_zero,he]
  | some j =>
    have hs : (∑ i, a i * slack i (some j) ^ 2) = a j := by
      rw [sum_eq_single j]
      · simp [slack_some]
      · intro i _ hne
        simp [slack_some,Ne.symm hne]
      simp
    rw [hs]
    simp only [lift_some,a,add_sub_cancel]

theorem separator {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (hs : ∀ J, energy V F J < ∑ i, d i * F.f J i ^ 2)
    {x : Ambient n} (hx : x ∈ rays V F) (hne : x ≠ 0) :
    x none ^ 2 < ∑ i, d i * x (some i) ^ 2 := by
  rcases mem_rays.mp hx with ⟨J,b,rfl⟩|⟨i,b,rfl⟩
  · have hn : b ≠ 0 := fun h => hne (by rw [h,zero_smul])
    have he := mul_lt_mul_of_pos_left (hs J) (sq_pos_of_ne_zero hn)
    simp only [PiLp.smul_apply,smul_eq_mul,mul_pow,lift_none,lift_some]
    simpa only [mul_sum,mul_left_comm (b^2)] using he
  have hn : b ≠ 0 := fun h => hne (by rw [h,zero_smul])
  simp only [PiLp.smul_apply,smul_eq_mul,slack_none,mul_zero,zero_pow (by decide : 2 ≠ 0)]
  refine sum_pos' (fun j _ => mul_nonneg (hd j).le (sq_nonneg _))
    ⟨i,mem_univ _,?_⟩
  simpa [slack_some] using mul_pos (hd i) (sq_pos_of_ne_zero hn)

theorem Correlation.paid (h : Correlation V F) : Paid (loss V F) := by
  obtain ⟨K,hK,Z,hZ,h1⟩ := h
  intro d hd hd1
  by_contra! hp
  have hs (J) : energy V F J < ∑ i, d i * F.f J i ^ 2 := by
    have hh := hp J
    rw [read_loss F J hd1] at hh
    exact sub_pos.mp hh
  obtain ⟨m,x,_,hx,rfl⟩ := K.finite_moments hZ
  simp only [map_sum,read_atom] at h1
  rw [hK] at hx
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! hz
    have hh := h1 none
    simp [hz] at hh
  have hlt : (∑ j, x j none ^ 2) < ∑ j, ∑ i, d i * x j (some i) ^ 2 := by
    refine sum_lt_sum (fun k _ => ?_) ⟨j,mem_univ _,separator hd hs (hx j) hj⟩
    by_cases he : x k = 0
    · simp [he]
    exact (separator hd hs (hx k) he).le
  rw [sum_comm] at hlt
  simp only [← mul_sum,h1,mul_one,hd1,lt_self_iff_false] at hlt

theorem sharp_iff [NeZero n] :
    Sharp V ↔ ∀ F : Table n r, Correlation V F :=
  ⟨fun h F => (short h F).correlation,
   fun h => sharp_of_paid (fun F => (h F).paid)⟩

end RA18.Weight.Mixture
