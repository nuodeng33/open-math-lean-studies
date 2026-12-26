module

public import RankCompetition.NR01.OddEleven

/-!
A rectangular factorization gives two bounded orthant sections. We
apply the same construction to both sides, normalizing each vector by
the sum of its own coordinates. No common row sums are needed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Module Finset
open scoped Classical
namespace RankCompetition.NR01.Restriction
open RankCompetition.NR01.Odd
open Slice

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def total (K : Type*) [Fintype K] : (K → ℝ) →ₗ[ℝ] ℝ :=
  ∑ k : K, LinearMap.proj k

@[simp] theorem total_apply (x : K → ℝ) : total K x = ∑ k, x k := by
  simp [total,LinearMap.sum_apply]

theorem total_pos {x : K → ℝ} (hx : ∀ k, 0 ≤ x k) (hne : x ≠ 0) :
    0 < total K x := by
  rw [total_apply]
  refine sum_pos' (fun k _ => hx k) ?_
  by_contra! hh
  exact hne (funext fun k => le_antisymm (hh k (mem_univ k)) (hx k))

structure Family (I K : Type*) where
  a : I → K → ℝ
  nn : ∀ i k, 0 ≤ a i k
  used : ∀ k, ∃ i, 0 < a i k

namespace Family

variable (p : Family I K) (q : Family J K)

def space := Submodule.span ℝ (Set.range p.a)
def dir := p.space ⊓ (total K).ker
def sum := ∑ i, p.a i
def unit (x : K → ℝ) := (total K x)⁻¹ • x
def base := unit p.sum

variable [Nonempty K]

omit [Fintype I] [Fintype K] [Nonempty K] in
theorem mem (i : I) : p.a i ∈ p.space := Submodule.subset_span ⟨i,rfl⟩

omit [Fintype K] [Nonempty K] in
theorem sum_pos (k : K) : 0 < p.sum k := by
  obtain ⟨i,h⟩ := p.used k
  rw [sum, Finset.sum_apply]
  exact sum_pos' (fun j _ => p.nn j k) ⟨i,mem_univ i,h⟩

theorem sum_total : 0 < total K p.sum := by
  obtain ⟨k⟩ := ‹Nonempty K›
  exact total_pos (fun i => (p.sum_pos i).le) (fun e => (p.sum_pos k).ne' (congrFun e k))

theorem base_pos (k : K) : 0 < p.base k :=
  mul_pos (inv_pos.mpr p.sum_total) (p.sum_pos k)

omit [Nonempty K] in
theorem base_mem : p.base ∈ p.space :=
  p.space.smul_mem _ (p.space.sum_mem (fun i _ => p.mem i))

theorem base_total : total K p.base = 1 := by
  rw [base,unit,map_smul,smul_eq_mul,inv_mul_cancel₀ p.sum_total.ne']

theorem normalized (x : K → ℝ) :
    x - p.base ∈ p.dir ↔ x ∈ p.space ∧ total K x = 1 := by
  rw [dir, Submodule.mem_inf, LinearMap.mem_ker,map_sub,p.base_total,sub_eq_zero]
  exact and_congr_left' (p.space.sub_mem_iff_left p.base_mem)

theorem feasible (i : I) (hi : p.a i ≠ 0) :
    Feasible p.dir p.base (unit (p.a i)) := by
  have h := total_pos (p.nn i) hi
  refine ⟨(p.normalized _).mpr ⟨p.space.smul_mem _ (p.mem i),?_⟩,
    fun k => mul_nonneg (inv_nonneg.mpr h.le) (p.nn i k)⟩
  rw [unit,map_smul,smul_eq_mul,inv_mul_cancel₀ h.ne']

omit [Fintype I] [Nonempty K] in
theorem no_ray : NoRay p.dir := by
  intro z hz h
  by_contra he
  exact (total_pos h he).ne' hz.2

theorem dimension : finrank ℝ p.dir < finrank ℝ p.space := by
  by_contra! hh
  have he : p.dir = p.space := Submodule.eq_of_le_of_finrank_le inf_le_left hh
  have h : p.base ∈ p.dir := by rw [he]; exact p.base_mem
  have ht : total K p.base = 0 := h.2
  exact zero_ne_one (ht.symm.trans p.base_total)

def image : (K → ℝ) →ₗ[ℝ] (J → ℝ) := (Matrix.of q.a).mulVecLin

omit [Fintype J] [Nonempty K] in
theorem image_apply (x : K → ℝ) (j : J) : q.image x j = ∑ k, q.a j k * x k := rfl

omit [Fintype J] [Nonempty K] in
theorem vanish {x y : K → ℝ} (hx : ∀ k, 0 ≤ x k)
    (h : active x ⊆ active y) {j : J} (hz : q.image x j = 0) :
    q.image y j = 0 := by
  rw [image_apply] at hz ⊢
  have he := (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun k _ => mul_nonneg (q.nn j k) (hx k))).mp hz
  refine sum_eq_zero fun k hk => ?_
  rcases mul_eq_zero.mp (he k hk) with h₁|h₁
  · rw [h₁,zero_mul]
  · rw [mem_active.mp (h (mem_active.mpr h₁)),mul_zero]

omit [Fintype J] in
theorem nonzero (x : Points p.dir p.base) : q.image x.val ≠ 0 := by
  intro hx
  have ht := ((p.normalized _).mp x.property.1.1).2
  have he (k : K) : x.val k = 0 := by
    obtain ⟨i,hi⟩ := q.used k
    have h : ∑ l, q.a i l * x.val l = 0 := congrFun hx i
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (s := univ)
      (fun l _ => mul_nonneg (q.nn i l) (x.property.1.2 l))).mp h k (mem_univ k))).resolve_left hi.ne'
  simp [he] at ht

omit [Fintype J] in
theorem support (i : I) (hi : p.a i ≠ 0) :
    ∃ x : Points p.dir p.base, ∀ j : J, q.image (p.a i) j = 0 → q.image x.val j = 0 := by
  obtain ⟨x,hx⟩ := vertex_above (p.feasible i hi)
  refine ⟨x,fun _ => q.vanish (p.nn i) ?_⟩
  intro k hk
  apply hx
  simp [unit,mem_active.mp hk]

/- A face containing two different points contains two different vertices. -/
omit [Nonempty K] in
theorem second {W : Submodule ℝ (K → ℝ)} {b y : K → ℝ} (hW : NoRay W)
    (v : Points W b) (hy : Feasible W b y) (he : y ≠ v.val) :
    ∃ w : Points W b, w ≠ v ∧ active v.val ∩ active y ⊆ active w.val := by
  let z := y - v.val
  have hzw : z ∈ W := diff_mem hy.1 v.property.1.1
  by_cases ht : ¬active y ⊆ active v.val
  · obtain ⟨w,hw⟩ := vertex_above hy
    refine ⟨w,?_,inter_subset_right.trans hw⟩
    rintro rfl
    exact ht hw
  have ht := of_not_not ht
  have hneg : ∃ k ∈ univ, z k < 0 := by
    by_contra! hn
    exact he (sub_eq_zero.mp (hW _ hzw (fun k => hn k (mem_univ _))))
  obtain ⟨t,_,hp,k,_,_,hk,hz⟩ := step (fun k _ => hy.2 k)
    (fun i _ h => by
      have h₀ := mem_active.mp (ht (mem_active.mpr h))
      simp [z,h,h₀]) hneg
  have hm : y + t • z - b ∈ W := by
    rw [add_sub_right_comm]
    exact W.add_mem hy.1 (W.smul_mem _ hzw)
  obtain ⟨w,hw⟩ := vertex_above (W:=W) (b:=b) (x:=y+t • z)
    ⟨hm,fun i => hp i (mem_univ _)⟩
  refine ⟨w,?_,?_⟩
  · rintro rfl
    have e := mem_active.mp (hw (mem_active.mpr hz))
    exact hk.not_ge (by simpa [z,e] using hy.2 k)
  · intro i hi
    obtain ⟨hv,hy'⟩ := mem_inter.mp hi
    apply hw
    simp [z,mem_active.mp hv,mem_active.mp hy']

end Family
end RankCompetition.NR01.Restriction
