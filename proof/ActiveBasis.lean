module
public import ActiveNormals
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset Set Submodule Module
variable {s : ℕ} {ι : Type*}

/-- Select exactly s−1 actual active inequality labels. Their equations together
with the given nonzero zero-sum row determine the feasible maximizer uniquely,
including when other constraints tie, or several labels carry the same linear form. -/
theorem active_basis {z : (Fin s → ℝ) →ₗ[ℝ] ℝ} (hz : z≠0)
    (L : ι → (Fin s → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    {x : Fin s → ℝ} (hx : x∈normalPoly z L b)
    (hker : ∀v, z v=0 → (∀j,L j x=b j → L j v=0) → v=0) :
    ∃ q : Finset ι, q.card=s-1 ∧ (∀j∈q, L j x=b j) ∧
        ∀y, z y=0 → (∀j∈q,L j y=b j) → y=x := by
  classical
  let D:=LinearMap.ker z
  let act : Set ι := {j | L j x = b j}
  let F (j : act) : Module.Dual ℝ D := (L j).comp D.subtype
  have hsp : span ℝ (Set.range F) = ⊤ := by
    apply top_unique;intro f _
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro v h
    have hv : v.val=0 := hker v.val v.property (fun j hj =>
      ((Submodule.mem_iInf _).mp h ⟨j,hj⟩ : v ∈ LinearMap.ker (F ⟨j,hj⟩)))
    have hv' : v=0 := Subtype.ext hv
    simp [hv']
  obtain ⟨t,ht,hc,hspan,_⟩:=exists_finset_span_eq_linearIndepOn ℝ (Set.range F)
  have select (u : t) : ∃j : act,F j=u.val := ht u.property
  choose g hg using select
  let l (u : t) : ι := (g u).val
  have hin : Function.Injective l := by
    intro i j e; apply Subtype.ext
    have h : g i=g j := Subtype.ext e
    rw [←hg i,←hg j,h]
  let q:=Finset.univ.image l
  have hcard : q.card = s-1 := by
    dsimp only [q];rw [Finset.card_image_of_injective _ hin,card_univ,Fintype.card_coe,hc,hsp,finrank_top,
      Subspace.dual_finrank_eq]
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hz
    rw [Module.finrank_fin_fun] at h;dsimp only [D];omega
  have hact : ∀j∈q, L j x=b j := by intro j hj;obtain ⟨u,_,rfl⟩:=mem_image.mp hj;exact (g u).property
  refine ⟨q,hcard,hact,?_⟩
  intro y hy hya
  have hzv : z (y-x)=0 := by simp [hy,hx.1]
  let v : D := ⟨y-x,hzv⟩
  let ev : Module.Dual ℝ D →ₗ[ℝ] ℝ := LinearMap.applyₗ v
  have hzall : span ℝ (t : Set (Module.Dual ℝ D)) ≤ LinearMap.ker ev := by
    apply span_le.mpr;intro f hf
    let u:t:=⟨f,hf⟩
    have hlu : l u∈q := mem_image.mpr ⟨u,mem_univ _,rfl⟩
    change f v=0
    rw [show f = F (g u) from (hg u).symm]
    change L (l u) (y-x)=0
    rw [map_sub,hya _ hlu,hact _ hlu,sub_self]
  have hj (j:ι) (ha : L j x=b j) : L j (y-x)=0 := by
    have h : F ⟨j,ha⟩ ∈ span ℝ (t : Set (Module.Dual ℝ D)) := by
      rw [hspan];exact subset_span ⟨⟨j,ha⟩,rfl⟩
    exact hzall h
  exact sub_eq_zero.mp (hker _ hzv hj)
end StructureCompetition.Angular.WeightedCube
