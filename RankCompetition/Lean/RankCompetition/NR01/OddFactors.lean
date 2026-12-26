module

public import RankCompetition.NR01.OddPolygon
public import RankCompetition.NR01.OddFace

/-!
# From a real factorization to two bounded coordinate slices

The normalization is recovered from the row data. The only preliminary
change to a factorization is to replace zero terms by equal shares of a
nonzero term. This works also for a factorization padded up to a budget.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Module Finset
open scoped Classical Matrix
namespace RankCompetition.NR01.Odd

variable {n r : ℕ}

structure Pair (n r : ℕ) where
  U : Fin n → Fin r → ℝ
  H : Fin n → Fin r → ℝ
  u_nn : ∀ i k, 0 ≤ U i k
  h_nn : ∀ j k, 0 ≤ H j k
  u_pos : ∀ k, ∃ i, 0 < U i k
  h_pos : ∀ k, ∃ j, 0 < H j k
  prod : ∀ i j, ∑ k, U i k * H j k = Gon.G i j

namespace Pair

theorem of_factors [NeZero n] (h3 : 3 ≤ n) (h : Factors (slack n) r) :
    Nonempty (Pair n r) := by
  obtain ⟨u,h,hu,hh,he⟩ := h
  let A (i : Fin n) := u i.rev
  let B (j : Fin n) (k : Fin r) := h k j
  have hprod (i j : Fin n) : ∑ k, A i k * B j k = Gon.G i j :=
    (he i.rev j).symm.trans (Gon.rev_entry i j)
  have hex : ∃ k, 0 < A (Gon.mid n) k * B 0 k := by
    by_contra! hnz
    have he' := hprod (Gon.mid n) 0
    change _ = Gon.column (0 : Fin n) (Gon.mid n) at he'
    have hs : ∑ k, A (Gon.mid n) k * B 0 k ≤ 0 :=
      sum_nonpos fun k _ => hnz k
    rw [he'] at hs
    exact (Gon.mid_pos h3).not_ge hs
  obtain ⟨a, ha⟩ := hex
  have ua : 0 < A (Gon.mid n) a := pos_of_mul_pos_left ha (hh a 0)
  have ba : 0 < B 0 a := pos_of_mul_pos_right ha (hu _ a)
  let live (k : Fin r) := (∃ i, 0 < A i k) ∧ (∃ j, 0 < B j k)
  let S := univ.filter fun k => k = a ∨ ¬live k
  have has : a ∈ S := mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨a,has⟩
  have hlive {k : Fin r} (hk : k ∉ S) : live k := by
    by_contra hn'
    exact hk (mem_filter.mpr ⟨mem_univ _,Or.inr hn'⟩)
  let A' (i : Fin n) (k : Fin r) := if k ∈ S then A i a else A i k
  let B' (j : Fin n) (k : Fin r) := if k ∈ S then B j a / S.card else B j k
  refine ⟨⟨A',B',?_,?_,?_,?_,?_⟩⟩
  · intro i k
    unfold A'
    split <;> exact hu _ _
  · intro j k
    unfold B'
    split
    · exact div_nonneg (hh _ _) hs.le
    · exact hh _ _
  · intro k
    by_cases hk : k ∈ S
    · exact ⟨Gon.mid n, by simpa [A',hk] using ua⟩
    · simpa only [A', hk, ite_false] using (hlive hk).1
  · intro k
    by_cases hk : k ∈ S
    · exact ⟨0, by simpa [B',hk] using div_pos ba hs⟩
    · simpa only [B', hk, ite_false] using (hlive hk).2
  · intro i j
    rw [← hprod, ← sum_add_sum_compl S, ← sum_add_sum_compl S (fun k => A i k * B j k)]
    congr 1
    · have hold : ∑ k ∈ S, A i k * B j k = A i a * B j a := by
        refine sum_eq_single_of_mem a has ?_
        intro k hk hne
        have hdead := (mem_filter.mp hk).2.resolve_left hne
        by_contra hne'
        obtain ⟨hA, hB⟩ := mul_ne_zero_iff.mp hne'
        exact hdead ⟨⟨i, (hu _ _).lt_of_ne hA.symm⟩, ⟨j, (hh _ _).lt_of_ne hB.symm⟩⟩
      rw [hold]
      calc
        _ = ∑ _k ∈ S, A i a * (B j a / S.card) :=
          sum_congr rfl fun k hk => by simp [A', B', hk]
        _ = _ := by
          rw [sum_const, nsmul_eq_mul]
          field_simp
    · exact sum_congr rfl fun k hk => by simp [A', B', mem_compl.mp hk]

variable (p : Pair n r)

def flip : Pair n r where
  U := p.H
  H := p.U
  u_nn := p.h_nn
  h_nn := p.u_nn
  u_pos := p.h_pos
  h_pos := p.u_pos
  prod := fun i j => by
    simpa only [mul_comm, Gon.symm j i] using p.prod j i

@[simp] theorem flip_flip : p.flip.flip = p := rfl

def space : Submodule ℝ (Fin r → ℝ) := Submodule.span ℝ (Set.range p.H)
def image : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (Matrix.of p.U).mulVecLin

theorem image_apply (z : Fin r → ℝ) (i : Fin n) :
    p.image z i = ∑ k, p.U i k * z k := rfl

theorem image_H (j : Fin n) : p.image (p.H j) = Gon.column j := funext fun i => p.prod i j

theorem H_mem (j : Fin n) : p.H j ∈ p.space := Submodule.subset_span ⟨j,rfl⟩

theorem image_space : p.space.map p.image = Gon.hull n := by
  rw [space, Submodule.map_span, ← Set.range_comp]
  have he : p.image ∘ p.H = Gon.column := funext (p.image_H)
  rw [he]
  rfl

theorem image_mem {z : Fin r → ℝ} (hz : z ∈ p.space) : p.image z ∈ Gon.hull n :=
  p.image_space ▸ Submodule.mem_map.mpr ⟨z,hz,rfl⟩

theorem image_rank : finrank ℝ p.image.range = finrank ℝ p.flip.space := by
  rw [image, Matrix.finrank_range_mulVecLin, ← Matrix.rank_transpose]
  rfl

theorem row_rank_sum :
    finrank ℝ p.space + finrank ℝ p.flip.space ≤ 3 + r := by
  let U := Matrix.of p.U
  let H := (Matrix.of p.H)ᵀ
  have he : U * H = Matrix.of (@Gon.G n) := by
    ext i j
    exact p.prod i j
  have h := Matrix.rank_mul_ge U H
  rw [he, Fintype.card_fin] at h
  have hU : U.rank = finrank ℝ p.flip.space := by
    rw [← Matrix.rank_transpose]
    rfl
  have hH : H.rank = finrank ℝ p.space := rfl
  rw [hU,hH] at h
  have := Gon.rank_bound n
  omega

theorem image_nn {z : Fin r → ℝ} (hz : ∀ k, 0 ≤ z k) (i : Fin n) :
    0 ≤ p.image z i := by
  rw [image_apply]
  exact sum_nonneg fun k _ => mul_nonneg (p.u_nn i k) (hz k)

theorem image_vanish {z : Fin r → ℝ} (hz : ∀ k, 0 ≤ z k) {i : Fin n}
    (hi : p.image z i = 0) (k : Fin r) : p.U i k * z k = 0 := by
  rw [image_apply] at hi
  exact (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun l _ => mul_nonneg (p.u_nn i l) (hz l))).mp hi k (mem_univ _)

theorem nonnegative_kernel {z : Fin r → ℝ} (hz : ∀ k, 0 ≤ z k)
    (he : p.image z = 0) : z = 0 := by
  funext k
  obtain ⟨i, hi⟩ := p.u_pos k
  exact (mul_eq_zero.mp (p.image_vanish hz (congrFun he i) k)).resolve_left hi.ne'

variable [NeZero n]

def mass : (Fin r → ℝ) →ₗ[ℝ] ℝ := (Gon.mass n).comp p.image
def project : (Fin r → ℝ) →ₗ[ℝ] ℂ := (Gon.point n).comp p.image
def dir : Submodule ℝ (Fin r → ℝ) := p.space ⊓ p.mass.ker
def base : Fin r → ℝ := (n:ℝ)⁻¹ • ∑ j, p.H j

theorem dir_iff (z : Fin r → ℝ) : z ∈ p.dir ↔ z ∈ p.space ∧ p.mass z = 0 := Iff.rfl

theorem mass_H (h3 : 3 ≤ n) (j : Fin n) : p.mass (p.H j) = 1 := by
  rw [mass, LinearMap.comp_apply, image_H, Gon.mass_column h3]

omit [NeZero n] in
theorem base_mem : p.base ∈ p.space :=
  p.space.smul_mem _ (p.space.sum_mem fun j _ => p.H_mem j)

theorem base_pos (k : Fin r) : 0 < p.base k := by
  obtain ⟨j, hj⟩ := p.h_pos k
  have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [base, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  exact mul_pos (by positivity) (sum_pos' (fun i _ => p.h_nn i k) ⟨j,mem_univ _,hj⟩)

theorem base_mass (h3 : 3 ≤ n) : p.mass p.base = 1 := by
  simp [base, map_sum, p.mass_H h3, (NeZero.ne n)]

theorem normalized (h3 : 3 ≤ n) (z : Fin r → ℝ) :
    z - p.base ∈ p.dir ↔ z ∈ p.space ∧ p.mass z = 1 := by
  rw [dir_iff, map_sub, p.base_mass h3, sub_eq_zero]
  exact and_congr_left' (p.space.sub_mem_iff_left p.base_mem)

theorem no_ray (h3 : 3 ≤ n) : Slice.NoRay p.dir := by
  intro z hz hp
  obtain ⟨hmem,hm⟩ := (p.dir_iff _).mp hz
  exact p.nonnegative_kernel hp (Gon.nonnegative_zero h3
    (p.image_mem hmem) (p.image_nn hp) hm)

theorem H_feasible (h3 : 3 ≤ n) (j : Fin n) :
    Slice.Feasible p.dir p.base (p.H j) :=
  ⟨(p.normalized h3 _).mpr ⟨p.H_mem j, p.mass_H h3 j⟩, p.h_nn j⟩

end Pair
end RankCompetition.NR01.Odd
