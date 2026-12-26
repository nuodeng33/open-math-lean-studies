module

public import RankCompetition.TR05.CubeRoute
public import RankCompetition.TR05.CubeTree

/-!
A separation witness in the limiting corner basis yields an
injective mixed block with actual ordinary summands.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Binary

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Growth
variable {d k j : ℕ}

open RankCompetition.TR05.Confluence Filter
open scoped Topology
variable (a b c : Fin d) (base : Fin k → Row d)

def fused (v : Position d) (x : Fin j → Position d) :
    (Jet d × (Fin j → Coeff d)) →ₗ[ℝ] Ambient d :=
  (jet v).coprod (assemble (tang (cube d)) x)

def Solves (d j : ℕ) := ∃ v : Position d, ∃ x : Fin j → Position d,
  Function.Injective (fused v x)

theorem lift_append {A : Fin k → ℕ} {l : List ℕ}
    (hd : finrank ℝ (fixed d l) = 2*d+1+k*(d+1))
    (hm : l.all (allowed a b c A) = true) (h : Fits d l j) :
    ∃ (t : ℝ) (x : Fin j → Position d), Function.Injective
      ((frame a b c (centers d A) t).coprod (assemble (tang (cube d)) x)) := by
  obtain ⟨x,hx⟩ := h
  let B := assemble (tang (cube d)) x
  let e : Marked d k ≃ₗ[ℝ] (fixed d l) := LinearEquiv.ofFinrankEq _ _ (by
    rw [hd,finrank_prod,finrank_pi_fintype]
    simp only [Jet,Coeff,Piece,finrank_prod,finrank_pi,finrank_self,
      sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    ring)
  let H := ((fixed d l).subtype.comp e.toLinearMap).coprod B
  let L := fun t => (frame a b c (centers d A) t).coprod B
  have hi : Function.Injective H := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨w,v⟩ hw
    change (e w : Ambient d) + B v = 0 at hw
    have hh : B v ∈ fixed d l := by
      rw [eq_neg_of_add_eq_zero_right hw]
      exact Submodule.neg_mem _ (e w).property
    have hv : v = 0 := hx v hh
    rw [hv,map_zero,add_zero] at hw
    exact Prod.ext (e.injective ((show e w = 0 from Subtype.ext hw).trans (map_zero _).symm)) hv
  have hlim (z) : H z ∈ attainable L := by
    obtain ⟨g,hg,ha⟩ := provide_all a b c A l hm (e z.1).property
    refine ⟨_,hg.add (tendsto_const_nhds (x:=B z.2)),?_⟩
    filter_upwards [ha] with t ht
    obtain ⟨u,hu⟩ := ht
    exact ⟨(u,z.2),congrArg (· + B z.2) hu⟩
  obtain ⟨t,ht⟩ := (via_limits hi hlim).exists
  exact ⟨t,x,ht⟩

theorem certify {A : Fin k → ℕ} {l : List ℕ}
    (hd : finrank ℝ (fixed d l) = 2*d+1+k*(d+1))
    (hm : l.all (allowed a b c A) = true) (h : Fits d l j) :
    Solves d (k+j) := by
  obtain ⟨t,x,ht⟩ := lift_append a b c hd hm h
  let f : Fin k ⊕ Fin j ≃ Fin (k+j) := finSumFinEquiv
  let y := Sum.elim (point ∘ centers d A) x
  refine ⟨velocity a b c t,y ∘ f.symm,LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr ?_)⟩
  rintro ⟨z,w⟩ he
  let u := fun i => w (f (.inl i))
  let v := fun i => w (f (.inr i))
  have h₀ : ((z,u),v) = 0 := by
    apply ht
    rw [map_zero]
    rw [fused,LinearMap.coprod_apply,assemble_apply,← f.sum_comp,Fintype.sum_sum_type] at he
    simpa only [frame,LinearMap.coprod_apply,assemble_apply,u,v,Function.comp_apply,
      Equiv.symm_apply_apply,y,Sum.elim_inl,Sum.elim_inr,add_assoc] using he
  refine Prod.ext (congrArg (fun a => a.1.1) h₀) ?_
  ext i : 1
  obtain ⟨j,rfl⟩ := f.surjective i
  cases j with
  | inl j => exact congrFun (congrArg (fun z => z.1.2) h₀) j
  | inr j => exact congrFun (congrArg Prod.snd h₀) j

end RankCompetition.TR05.Binary
