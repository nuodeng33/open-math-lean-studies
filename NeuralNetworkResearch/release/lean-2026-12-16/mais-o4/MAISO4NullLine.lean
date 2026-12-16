import MAISO4Rank

/-! # Corank one: the support of the unique dependence -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}



def nullLine (W : Net n m) (z : X m) : Prop :=
  W.mulVec z = 0 ∧ (∑ i, z i ^ 2) = 1 ∧
    ∀ x : X m, W.mulVec x = 0 → ∃ a : ℝ, ∀ i, x i = a * z i

theorem unit_kernel {W : Net n m} (hm : m = n+1) (hr : W.rank = n) :
    ∃ z : X m, nullLine W z := by
  have hf := W.mulVecLin.finrank_range_add_finrank_ker
  change W.rank + Module.finrank ℝ (LinearMap.ker W.mulVecLin) = Module.finrank ℝ (X m) at hf
  have he : Module.finrank ℝ (X m) = m := by simp [X]
  rw [he,hr] at hf
  have h1 : Module.finrank ℝ (LinearMap.ker W.mulVecLin) = 1 := Nat.add_left_cancel (hf.trans hm)
  obtain ⟨v,hv,hs⟩ := finrank_eq_one_iff'.mp h1
  let u := (v : X m)
  have hu : u ≠ 0 := fun he => hv (Subtype.ext he)
  have hk : W.mulVec u = 0 := v.property
  have hp : 0 < u ⬝ᵥ u :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hu))
  let r := Real.sqrt (u ⬝ᵥ u)
  have hr' : 0 < r := Real.sqrt_pos.2 hp
  refine ⟨r⁻¹ • u, ?_,?_,?_⟩
  · rw [Matrix.mulVec_smul,hk,smul_zero]
  · simp only [pow_two]
    change (r⁻¹ • u) ⬝ᵥ (r⁻¹ • u) = 1
    have hr2 : r ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hp.le
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←hr2]
    field_simp
  · intro x hx
    obtain ⟨a,ha⟩ := hs ⟨x,hx⟩
    have hax : a • u = x := congrArg Subtype.val ha
    refine ⟨a*r,fun i => ?_⟩
    rw [←hax,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    field_simp

theorem supported_columns {W : Net n m} {z : X m} (hk : nullLine W z) (i : Fin m)
    (hi : z i = 0) : W.col i ∉ remaining W i := by
  let V := LinearMap.ker (LinearMap.proj i : X m →ₗ[ℝ] ℝ)
  have hsub : remaining W i ≤ V.map W.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    refine ⟨Pi.single j 1,?_,W.mulVec_single_one j⟩
    change (Pi.single j 1 : X m) i = 0
    exact Pi.single_eq_of_ne (Ne.symm hj) _
  intro hx
  obtain ⟨x,h0,he⟩ := hsub hx
  change x i = 0 at h0
  change W.mulVec x = W.col i at he
  have hker : W.mulVec (Pi.single i 1 - x) = 0 := by
    rw [Matrix.mulVec_sub,W.mulVec_single_one,he,sub_self]
  obtain ⟨_,ha⟩ := hk.2.2 _ hker
  simpa [h0,hi] using ha i

theorem outside_support {W : Net n m} {z : X m} (hk : nullLine W z) (i : Fin m)
    (h : W.col i ∉ remaining W i) : z i = 0 := by
  by_contra hi
  have he : z i • W.col i + ∑ j ∈ Finset.univ.erase i, z j • W.col j = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun j => z j • W.col j) (Finset.mem_univ i)]
    ext r
    simpa [Finset.sum_apply, Matrix.col, Matrix.mulVec, dotProduct, mul_comm] using congrFun hk.1 r
  have hs : ∑ j ∈ Finset.univ.erase i, z j • W.col j ∈ remaining W i := by
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j,(Finset.mem_erase.mp hj).1,rfl⟩)
  have hm : z i • W.col i ∈ remaining W i := (eq_neg_of_add_eq_zero_left he).symm ▸
    (remaining W i).neg_mem hs
  exact h (by simpa [hi] using (remaining W i).smul_mem (z i)⁻¹ hm)

theorem minimal_relation {W : Net n m} {z : X m} (hk : nullLine W z) {x : X m}
    (hx : W.mulVec x = 0) (hn : x ≠ 0) : Function.support x = Function.support z := by
  obtain ⟨a,ha⟩ := hk.2.2 x hx
  have hne : a ≠ 0 := by
    intro he; apply hn; ext i; simp [ha,he]
  ext i
  simp [Function.mem_support,ha,hne]

#print axioms unit_kernel
#print axioms supported_columns
#print axioms outside_support
#print axioms minimal_relation

end
end MAIS.O4.Rank
