module

public import RankCompetition.TR05.JetGeneric
public import RankCompetition.TR05.JetTransport
public import RankCompetition.TR05.Confluent

/-!
Start with ordinary tangent independence at the active centers, with no conditions on the other centers.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {K Q I : Type} (H : Chart K Q)

def Ordinary (m : ℕ) := ∃ x : Fin m → K → ℝ,
  Function.Injective (Growth.assemble (tangent H) x)

def activeDepth (S : Finset I) (i : I) := if i ∈ S then 1 else 0

variable [Fintype K] [Fintype Q] [DecidableEq K]

omit [Fintype Q] in
theorem at_center (p : K → ℝ[X]) :
    (tangent H (ev p 0)).range ≤ window H ⊥ 1 2 p := by
  rintro _ ⟨u,rfl⟩
  rw [tangent_apply,← ev_base,← ev_diff]
  have he (F : Q → ℝ[X]) : ev F 0 = term F 0 := by
    funext z
    change (F z).eval 0 = (F z).coeff 0
    rw [← taylor_coeff_zero,taylor_zero]
  rw [he,he]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (window_base _ _ _ _ _ (by decide))) ?_
  have hh : term (diffPoly H p u.2) 0 = ∑ k, u.2 k • term (anglePoly H.mask p k) 0 := by
    funext z; simp [term,diffPoly]
  rw [hh]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (window_angle _ _ _ _ _ k (by decide))

theorem active_base (S : Finset I) (h : Ordinary H S.card) :
    ∃ p, S.card * (1 + Fintype.card K) ≤ finrank ℝ
      (pool H (activeDepth S) (fun i => 2 * activeDepth S i) p) := by
  obtain ⟨x,hx⟩ := h
  let e := S.equivFin
  let p (i : I) (k : K) := if h : i ∈ S then C (x (e ⟨i,h⟩) k) else 0
  have hc (i : S) : ev (p i) 0 = x (e i) := by
    funext k
    simp [ev,p,i.property]
  have ht : (Growth.assemble (tangent H) x).range ≤
      pool H (activeDepth S) (fun i => 2 * activeDepth S i) p := by
    rintro _ ⟨u,rfl⟩
    rw [Growth.assemble_apply]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨j,rfl⟩ := e.surjective i
    have h' := pool_in H (activeDepth S) (fun i => 2 * activeDepth S i) p j
    rw [show activeDepth S j = 1 from ite_eq_left j.property,mul_one] at h'
    rw [← hc]
    exact h' (at_center H (p j) (LinearMap.mem_range_self _ _))
  have hdim := Submodule.finrank_mono ht
  rw [LinearMap.finrank_range_of_inj hx] at hdim
  refine ⟨p,?_⟩
  simpa only [Tang,Pt,finrank_pi_fintype,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin,finrank_prod,Module.finrank_self,mul_one] using hdim

end RankCompetition.TR05.Jet
