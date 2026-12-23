module

public import StructureCompetition.IsolatedGaps.AllLines

/-! Passing complete lines to the coefficient closure without bounding the affine slope. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set Metric Topology Filter
open scoped Polynomial
noncomputable section

abbrev Plane := ℝ × ℝ
def perturb (d : ℕ) (v : Plane) : VectorAt d :=
  v.1 • coordinates (d+1) (X^3) + v.2 • coordinates (d+1) (X^4)

def Ruled (S : Set Plane) := ∀ x ∈ S, ∃ v : Plane, v ≠ 0 ∧ ∀ t : ℝ, x+t • v ∈ S

variable {d : ℕ} {S : Set (VectorAt d)}

lemma perturb_cont (d : ℕ) : Continuous (perturb d) := by unfold perturb;fun_prop

lemma perturb_add (d : ℕ) (x y : Plane) :
    perturb d (x+y) = perturb d x + perturb d y := by
  simp only [perturb,Prod.fst_add,Prod.snd_add,add_smul]
  abel

lemma perturb_coeff (d : ℕ) (r t : ℝ) :
    perturb d (r • (t,(1:ℝ))) = coordinates (d+1) (C r*slopeQuartic t) := by
  ext i
  simp only [perturb,coordinates,Pi.add_apply,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,slopeQuartic,coeff_C_mul,coeff_add]
  ring

abbrev Compass := ↥(sphere (0:Plane) 1)

def incidence (S : Set (VectorAt d)) : Set (VectorAt d × Compass) :=
  {x | ∀ r : ℝ, x.1 + perturb d (r • (x.2:Plane)) ∈ closure S}

lemma incidence_closed (S : Set (VectorAt d)) : IsClosed (incidence S) := by
  rw [incidence,Set.ofPred_forall]
  apply isClosed_iInter
  intro r
  exact isClosed_closure.preimage
    (show Continuous (fun x : VectorAt d × Compass => x.1 + perturb d (r • (x.2:Plane))) by
      exact continuous_fst.add ((perturb_cont _).comp (by fun_prop)))

lemma HasLine.normalized {x : VectorAt d} (h : HasLine S x) :
    x ∈ Prod.fst '' incidence S := by
  obtain ⟨t,ht⟩ := h
  let v : Plane := (t,1)
  have hv : v ≠ 0 := by intro he;have := congrArg Prod.snd he;norm_num [v] at this
  have hn : ‖v‖⁻¹ • v ∈ sphere (0:Plane) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  refine ⟨(x,⟨_,hn⟩),?_,rfl⟩
  intro r
  change x + perturb d (r • ‖v‖⁻¹ • v) ∈ closure S
  rw [smul_smul,perturb_coeff]
  exact subset_closure (ht _ (mul_C_mem _ (new_mem _ _)))

theorem closed_lines (h : ∀ x ∈ S, HasLine S x) {x : VectorAt d} (hx : x ∈ closure S) :
    ∃ v : Plane, v ≠ 0 ∧ ∀ r : ℝ, x + perturb d (r • v) ∈ closure S := by
  let : CompactSpace Compass := isCompact_iff_compactSpace.mp (isCompact_sphere ..)
  have hi : IsClosed (Prod.fst '' incidence S) :=
    isClosedMap_fst_of_compactSpace _ (incidence_closed S)
  obtain ⟨⟨y,v⟩,he,rfl⟩ := closure_minimal (fun y hy => (h y hy).normalized) hi hx
  refine ⟨v,?_,he⟩
  have hv := v.property
  rw [mem_sphere,dist_zero_right] at hv
  exact norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)

theorem plane_ruled (h : ∀ x ∈ S, HasLine S x) (y : VectorAt d) :
    Ruled {u | y + perturb d u ∈ closure S} := by
  intro x hx
  obtain ⟨v,hv,he⟩ := closed_lines h (x := y+perturb d x) hx
  refine ⟨v,hv,?_⟩
  intro t
  rw [mem_ofPred_eq,perturb_add,← add_assoc]
  exact he t

end

end StructureCompetition.IsolatedGaps
