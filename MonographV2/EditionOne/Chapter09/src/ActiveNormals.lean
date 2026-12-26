module
public import Hull
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset Set
variable {s : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
def normalPoly (z : (Fin s → ℝ) →ₗ[ℝ] ℝ)
    (L : ι → (Fin s → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ) : Set (Fin s → ℝ) :=
  {x | z x=0 ∧ ∀j, L j x≤b j}
def energy (x : Fin s → ℝ) : ℝ := ∑i,(x i)^2

/-- A maximum-energy feasible point has no feasible infinitesimal direction
annihilated by all active constraints. This gives the active-row argument without
assuming simplicial vertices, unique optima, or general position. -/
theorem activeNormals_separate (z : (Fin s → ℝ) →ₗ[ℝ] ℝ)
    (L : ι → (Fin s → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    {x : Fin s → ℝ} (hx : x∈normalPoly z L b)
    (hxmax : ∀ y∈normalPoly z L b, energy y≤energy x)
    {v : Fin s → ℝ} (hz : z v=0)
    (hv : ∀j, L j x=b j → L j v=0) : v=0 := by
  classical
  let radius (j : ι) : ℝ := if L j x=b j then 1 else (b j-L j x)/(|L j v|+1)
  have hR (j:ι) : 0<radius j := by
    dsimp only [radius];split_ifs with he
    · norm_num
    · exact div_pos (sub_pos.mpr (lt_of_le_of_ne (hx.2 j) he)) (by positivity)
  obtain ⟨j0,_,h0⟩:=exists_mem_eq_inf' (s:=univ) univ_nonempty radius
  let t:=radius j0
  have ht : 0<t := hR _
  have hj (j:ι) : t≤radius j := by
    dsimp only [t]; rw [←h0];exact inf'_le _ (mem_univ j)
  have bound (j:ι) : |t*L j v| ≤ b j-L j x := by
    have h:=hj j
    by_cases he : L j x=b j
    · simp [hv j he,he]
    · dsimp only [radius] at h;rw [ite_eq_right he] at h
      have he2 := (le_div_iff₀ (by positivity : 0 < |L j v|+1)).mp h
      rw [abs_mul,abs_of_pos ht];linarith
  have hp : x + t • v∈normalPoly z L b := by
    constructor
    · simp [map_add,map_smul,hx.1,hz]
    · intro j;rw [map_add,map_smul,smul_eq_mul];linarith [le_abs_self (t*L j v),bound j]
  have hm : x - t • v∈normalPoly z L b := by
    constructor
    · simp [map_sub,map_smul,hx.1,hz]
    · intro j;rw [map_sub,map_smul,smul_eq_mul];linarith [neg_le_abs (t*L j v),bound j]
  have hp' := hxmax _ hp
  have hm' := hxmax _ hm
  have e : energy (x + t • v)+energy (x-t • v)=2*energy x+2*t^2*energy v := by
    simp only [energy,mul_sum,←sum_add_distrib];apply sum_congr rfl
    intro i _; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
  have hn : 0≤energy v := sum_nonneg fun i _=>sq_nonneg _
  have he : energy v=0 := by
    apply le_antisymm _ hn
    apply le_of_mul_le_mul_right (a:=2*t^2) _ (by positivity)
    nlinarith only [e,hp',hm']
  funext i
  have hi := single_le_sum (f:=fun j=>(v j)^2) (fun j _=>sq_nonneg _) (mem_univ i)
  change (v i)^2 ≤ energy v at hi
  change v i=0
  rw [he] at hi; nlinarith

theorem exists_separating_active_normal (z : (Fin s → ℝ) →ₗ[ℝ] ℝ)
    (L : ι → (Fin s → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (hc : IsCompact (normalPoly z L b)) (hn : ∃y∈normalPoly z L b, y≠0) :
    ∃ x∈normalPoly z L b, x≠0 ∧ ∀v, z v=0 → (∀j, L j x=b j → L j v=0) → v=0 := by
  obtain ⟨y,hy,hy0⟩:=hn
  have he : Continuous (energy (s:=s)) := by unfold energy; fun_prop
  obtain ⟨x,hx,hm⟩:=hc.exists_isMaxOn ⟨y,hy⟩ he.continuousOn
  refine ⟨x,hx,?_,fun v hz hv => activeNormals_separate z L b hx hm hz hv⟩
  intro hx0
  have h := hm hy
  rw [hx0] at h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy0
  have hpos := (sq_pos_of_ne_zero hi).trans_le (single_le_sum (f:=fun j=>(y j)^2)
     (fun j _=>sq_nonneg _) (mem_univ i))
  simp [energy] at h; linarith
end StructureCompetition.Angular.WeightedCube
