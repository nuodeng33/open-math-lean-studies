module

public import RankCompetition.TR05.ColumnOpen
public import RankCompetition.TR05.FirstTerm

/-!
Detecting independence of ordinary tangents along every family of
curves with the indicated generic initial velocities.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}


variable (C : Chart K Q)
variable {P Y : Type} [Fintype P] [Fintype Y] [DecidableEq P]
variable {S : Finset P} {i : P}

def base (S : Finset P) : Nodes P Y K →ₗ[ℝ] Nodes P Y K where
  toFun z := (fun i => ((z.1 i).1,if i ∈ S then 0 else (z.1 i).2),z.2)
  map_add' a b := by
    refine Prod.ext ?_ rfl
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
    rfl
  map_smul' a b := by
    refine Prod.ext ?_ rfl
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
    rfl

def drift (S : Finset P) : Nodes P Y K →ₗ[ℝ] Nodes P Y K :=
  LinearMap.id - base S

def Robust (S : Finset P) (z : Nodes P Y K) : Prop :=
  ∀ c : ℝ → Nodes P Y K, Tendsto c (𝓝[≠] 0) (𝓝 z) →
    ∀ᶠ t in 𝓝[≠] (0:ℝ), Function.Injective
      (columns C ∅ (base S (c t) + t • drift S (c t)))

theorem robust_open [Fintype K] [Fintype Q] {z : Nodes P Y K}
    (h : Function.Injective (columns C ∅ z)) (S : Finset P) :
    General (Robust (Y:=Y) C S) := by
  obtain ⟨f,hf,⟨a,ha⟩,hi⟩ := general_injective (columns C ∅)
    (columns_poly C ∅) (a:=z) h
  have hn : ∃ y, f (base S y + drift S y) ≠ 0 := by
    refine ⟨a,?_⟩
    rwa [show base S a + drift S a = a by simp [drift]]
  refine (persistent hf (PMap.linear (base S)) (PMap.linear (drift S)) hn).mono ?_
  intro x hx c hc
  exact (hx c hc).mono fun _ ht => hi _ ht

def slopes (S : Finset P) (z : Nodes P Y K) (g : P → ℝ → Pt K) (t : ℝ) :
    Nodes P Y K :=
  (fun i => ((z.1 i).1,if i ∈ S then t⁻¹ • (g i t - (z.1 i).1) else (z.1 i).2),z.2)

omit [Fintype P] [Fintype Y] in
theorem approaches [Fintype K] {z : Nodes P Y K} {g : P → ℝ → Pt K}
    (h : ∀ i ∈ S, g i 0 = (z.1 i).1 ∧ HasDerivAt (g i) (z.1 i).2 0) :
    Tendsto (slopes S z g) (𝓝[≠] 0) (𝓝 z) := by
  rw [← Prod.eta z,nhds_prod_eq]
  refine Tendsto.prodMk ?_ tendsto_const_nhds
  apply tendsto_pi_nhds.mpr
  intro i
  rw [← Prod.eta (z.1 i),nhds_prod_eq]
  refine Tendsto.prodMk tendsto_const_nhds ?_
  by_cases e : i ∈ S
  · obtain ⟨he,hg⟩ := h i e
    simpa only [slopes,ite_eq_left e,zero_add,he] using hg.tendsto_slope_zero
  simpa only [slopes,ite_eq_right e] using
    (tendsto_const_nhds (x:=(z.1 i).2) (f:=𝓝[≠] (0:ℝ)))

omit [Fintype P] [Fintype Y] in
theorem actual (S : Finset P) (z : Nodes P Y K) (g : P → ℝ → Pt K)
    {t : ℝ} (ht : t ≠ 0) :
    base S (slopes S z g t) + t • drift S (slopes S z g t) =
      ((fun i => ((z.1 i).1, if i ∈ S then g i t - (z.1 i).1 else (z.1 i).2)),z.2) := by
  apply Prod.ext
  · funext i
    apply Prod.ext <;> by_cases h : i ∈ S <;> simp [base,drift,slopes,h,smul_smul,ht]
  · simp [base,drift,slopes]

end RankCompetition.TR05.Confluence
