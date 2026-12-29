module

public import RankCompetition.TR05.JetQuotient
public import RankCompetition.TR05.JetRank

/-!
The column span over the truncated polynomial algebra agrees exactly with the real derivative image.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {I K Q : Type} [Fintype I] [Fintype K] [Fintype Q] [DecidableEq K]
    {b : I → ℕ}

abbrev Arrays (b : I → ℕ) (K : Type) := ∀ i, K → Local (b i)

def path (x : Data b K) : Arrays b K := fun i k => red (b i) (input (x i) k)

def col (A : Q → Finset K) (hb : ∀ i, 0 < b i) (f : Arrays b K)
    (i : I) (k : K) (v : Local (b i)) (q : Q) : ℝ :=
  if k ∈ A q then lastCoeff (b i) (hb i) (v * ∏ j ∈ (A q).erase k, f i j) else 0

def columns (A : Q → Finset K) (hb : ∀ i, 0 < b i) (f : Arrays b K) :=
  Submodule.span ℝ {z : Q → ℝ | ∃ i k v, z = col A hb f i k v}

omit [Fintype K] [Fintype I] [Fintype Q] in
theorem col_mem (A : Q → Finset K) (hb : ∀ i, 0 < b i) (f : Arrays b K)
    (i : I) (k : K) (v : Local (b i)) : col A hb f i k v ∈ columns A hb f :=
  Submodule.subset_span ⟨i,k,v,rfl⟩

theorem single_raw (A : Q → Finset K) (hb : ∀ i, 0 < b i) (x : Data b K)
    (i : I) (k : K) (v : Local (b i)) :
    col A hb (path x) i k v ∈ tangentImage (output A b) x := by
  obtain ⟨u,hu⟩ := encode (b i) (Pi.single k v)
  refine ⟨Pi.single i u,?_⟩
  funext q
  change fderiv ℝ (total A (coeffs b)) x (Pi.single i u) q = _
  rw [selected]
  change (vary (A q) (x i) u).coeff (b i - 1) = _
  rw [← last_red (hb i),vary,map_sum]
  simp only [map_mul,item,map_prod,hu,Pi.single_apply]
  rw [col]
  by_cases he : k ∈ A q
  · rw [sum_eq_single k,ite_eq_left he,ite_eq_left rfl]
    · rfl
    · intro j _ hj
      simp [hj]
    · exact fun h => False.elim (h he)
  · rw [sum_eq_zero, map_zero,ite_eq_right he]
    intro j hj
    have hh : j ≠ k := fun e => he (e ▸ hj)
    simp [hh]

theorem tangent_columns (A : Q → Finset K) (hb : ∀ i, 0 < b i) (x : Data b K) :
    tangentImage (output A b) x = columns A hb (path x) := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    have he : fderiv ℝ (output A b) x u =
        ∑ i, ∑ k, col A hb (path x) i k (path u i k) := by
      funext q
      simp only [output,linearize,Finset.sum_apply]
      apply sum_congr rfl
      intro i _
      change (vary (A q) (x i) (u i)).coeff (b i - 1) = _
      rw [← last_red (hb i),vary,map_sum,map_sum]
      simp only [map_mul,item,map_prod,col,path]
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    change fderiv ℝ (output A b) x u ∈ _
    rw [he]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
      col_mem A hb (path x) i k (path u i k)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,k,v,rfl⟩
    exact single_raw A hb x i k v

theorem free_columns (A : Q → Finset K) (hb : ∀ i, 0 < b i) (f : Arrays b K)
    {d : ℕ} (h : d ≤ finrank ℝ (columns A hb f)) : Attains A b d := by
  choose x hx using fun i => encode (b i) (f i)
  have he : path x = f := by funext i k; exact hx i k
  exact ⟨x,by rw [tangent_columns A hb,he]; exact h⟩

end RankCompetition.TR05.Jet
