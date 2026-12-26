module

public import RankCompetition.NR01.TransferScaleReproduce
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Dual profiles of a given factorization with a private row.
The first one may be chosen to be a coordinate vector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Matrix
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer.Scale

variable {d : ℕ} {M : Square d}

def Resolves (U x : Frame d) (a : Profile 3) := ∀ i j,
  (∑ m, U j m*x i m) = if i = j then a i else 0

lemma resolve (U : Frame d) (hu : (arrange U).rank = 3) :
    ∃ x, Resolves U x (fun _ => 1) := by
  have hs := Matrix.mulVec_surjective_iff_rank_eq_card (M := arrange U)
  obtain hh := hs.mpr (by simpa using hu)
  choose x hx using (fun i : Fin 3 => hh (unitAt i))
  refine ⟨x,fun i j => ?_⟩
  have he := congrFun (hx i) j
  simpa only [arrange,Matrix.mulVec,dotProduct,Matrix.of_apply,unitAt,
    Pi.single_apply,eq_comm] using he

lemma choose_first (n : ℕ) (U : Frame d) (hu : (arrange U).rank = 3)
    {s : Fin d} (hs : 0 < U 0 s) (ht : ∀ i, i ≠ 0 → U i s = 0) :
    ∃ x a, Over n (x 0) ∧ (∀ i, 0 < a i) ∧ Resolves U x a := by
  obtain ⟨u,hh⟩ := resolve U hu
  refine ⟨fun i => if i = 0 then unitAt s else u i,
    fun i => if i = 0 then U 0 s else 1,?_,?_,?_⟩
  · simpa using over_unit n s
  · intro i
    change 0 < if i = 0 then U 0 s else 1
    split
    · exact hs
    norm_num
  intro i j
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      simp [unitAt,Pi.single_apply]
    simp [unitAt,Pi.single_apply,Ne.symm hj,ht j hj]
  simpa [hi] using hh i j

lemma resolve_left (U V x : Frame d) (a : Profile 3)
    (hM : M = (arrange U)ᵀ * arrange V) (hx : Resolves U x a) (i j) :
    bilinear M (x i) (unitAt j) = a i * V i j := by
  rw [bilinear_unit_right,hM]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,arrange,Matrix.of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (k : Fin 3) : (∑ l, x i l * (U k l * V k j)) =
      (if i = k then a i else 0)*V k j := by
    rw [← hx i k,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp [he]

lemma resolve_right (U V y : Frame d)
    (hM : M = (arrange U)ᵀ * arrange V) (hy : Resolves V y (fun _ => 1)) (i j) :
    bilinear M (unitAt i) (y j) = U j i := by
  rw [bilinear_unit_left,hM]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,arrange,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (k : Fin 3) : (∑ l, U k i * V k l * y j l) =
      U k i*(if j = k then (1:ℝ) else 0) := by
    rw [← hy j k,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp [he]

lemma resolve_both (U V x y : Frame d) (a : Profile 3)
    (hM : M = (arrange U)ᵀ * arrange V) (hx : Resolves U x a)
    (hy : Resolves V y (fun _ => 1)) (i j) :
    bilinear M (x i) (y j) = if i = j then a i else 0 := by
  rw [bilinear_apply]
  have he (m : Fin d) : (∑ l, x i l*M l m) = a i * V i m := by
    rw [← bilinear_unit_right]
    exact resolve_left U V x a hM hx _ _
  simp only [he,mul_assoc,← Finset.mul_sum,hy j i]
  by_cases heq : i = j
  · subst i
    simp
  simp [heq,Ne.symm heq]

end RankCompetition.NR01.Transfer.Scale
