import KSFullDenom

namespace KSTorus
open KSClifford Finset Topology
open scoped Matrix
noncomputable section

abbrev Circle := AddCircle (1:ℝ)
abbrev T (N : Type*) := N → Circle

variable {N : Type*} [Fintype N]

def proj : (N → ℝ) →+ T N where
  toFun x i := (x i : Circle)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype N] in
theorem lift (w : T N) : ∃ x, proj x = w := by
  have a (i : N) : ∃ t : ℝ, (t : Circle) = w i := by
    obtain ⟨b,_,h⟩ := AddCircle.eq_coe_Ico (w i)
    exact ⟨_,h⟩
  choose x hx using a
  exact ⟨x,funext hx⟩

def induce (Z : Mat ℤ N) : T N →+ T N where
  toFun x i := ∑ j, Z j i • x j
  map_zero' := by funext i; simp
  map_add' := by intro x y; funext i; simp [smul_add,sum_add_distrib]

theorem induceContinuous (Z : Mat ℤ N) : Continuous (induce Z) := by
  apply continuous_pi
  intro i
  exact continuous_finsetSum univ fun j _ => (continuous_zsmul _).comp (continuous_apply j)

theorem compose (Z W : Mat ℤ N) (x : T N) :
    induce Z (induce W x) = induce (W*Z) x := by
  funext i
  change (∑ j, Z j i • ∑ k, W k j • x k) = ∑ k, (W*Z) k i • x k
  simp only [Matrix.mul_apply,smul_sum,sum_smul,smul_smul]
  rw [sum_comm]
  exact sum_congr rfl (fun k _ => sum_congr rfl (fun j _ => by rw [mul_comm]))

theorem scalarId [DecidableEq N] (n : ℕ) (x : T N) :
    induce ((n:ℤ) • (1:Mat ℤ N)) x = n • x := by
  funext i
  simp [induce,Matrix.one_apply,mul_ite,ite_smul]

theorem coordinates [DecidableEq N] (Z : Mat ℤ N) (x : N → ℝ) :
    induce Z (proj x) = proj ((R (Q Z))ᵀ *ᵥ x) := by
  let m : ℝ →+ Circle := QuotientAddGroup.mk' _
  funext i
  change (∑ j, Z j i • m (x j)) = m (∑ j, R (Q Z) j i * x j)
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [rentry,qentry,Rat.cast_intCast,←zsmul_eq_mul,map_zsmul]

omit [Fintype N] in
theorem divided {n : ℕ} (h : 0 < n) (w : T N) : ∃ v, n • v = w := by
  obtain ⟨x,rfl⟩ := lift w
  have e : (n:ℝ) ≠ 0 := by exact_mod_cast h.ne'
  refine ⟨proj ((n:ℝ)⁻¹ • x),?_⟩
  rw [←map_nsmul,←Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ e]

theorem killed {n : ℕ} (h : 0 < n) : Set.Finite {x : T N | n • x = 0} := by
  apply (Set.Finite.pi fun _ : N => AddCircle.finite_torsion (1:ℝ) h).subset
  intro x hx i _
  exact congrFun hx i

theorem onto [DecidableEq N] {Z W : Mat ℤ N} {n : ℕ} (h : 0 < n)
    (e : W*Z = (n:ℤ) • (1:Mat ℤ N)) :
    Function.Surjective (induce Z) := by
  intro y
  obtain ⟨u,z⟩ := divided h y
  exact ⟨induce W u,by rw [compose,e,scalarId,z]⟩

theorem smallKernel [DecidableEq N] {Z W : Mat ℤ N} {n : ℕ} (h : 0 < n)
    (e : Z*W = (n:ℤ) • (1:Mat ℤ N)) :
    Set.Finite ((induce Z).ker : Set (T N)) := by
  apply (killed h).subset
  intro x hx
  change n • x = 0
  change induce Z x = 0 at hx
  rw [←scalarId,←e,←compose,hx,map_zero]

theorem cover [DecidableEq N] {Z W : Mat ℤ N} {n : ℕ} (h : 0 < n)
    (e : Z*W = (n:ℤ) • (1:Mat ℤ N)) (u : W*Z = (n:ℤ) • (1:Mat ℤ N)) :
    IsCoveringMap (induce Z) := by
  have c := induceContinuous Z
  have q := c.isClosedMap.isQuotientMap c (onto h u)
  exact (q.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom (f:=induce Z)
     (smallKernel h e).isDiscrete).isCoveringMap

end
end KSTorus
