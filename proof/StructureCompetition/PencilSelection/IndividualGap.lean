module

public import StructureCompetition.PencilSelection.FiveTail

/-!
# From the exact-degree sieve to a positive same-degree distance

PENCIL-SELECTION.md §4. Impose the cap on actual outputs before
taking closure. Near a polynomial of degree twenty-four every close
approximant of degree at most twenty-four has that exact degree.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open ThreeShared

/-- The fixed ambient window is used with an output cap of 24 below. -/
def degreeOutputs (m d : ℕ) : Set Ambient :=
  {x | ∃ p : ℝ[X], p.natDegree ≤ d ∧ (∃ V, Program initial m V ∧ p ∈ V) ∧ coefficients p = x}

def individuallyExact (U : Reg) (m : ℕ) : Prop :=
  ∀ p ∈ U, ∃ V, Program initial m V ∧ p ∈ V

def individuallyClosed (U : Reg) (m : ℕ) : Prop :=
  ∀ p ∈ U, ∃ q : ℕ → ℝ[X], CoeffLimit q p ∧ ∀ᶠ n in atTop,
    (q n).natDegree ≤ p.natDegree ∧ ∃ V, Program initial m V ∧ q n ∈ V

def firstWindow (x : Ambient) : FiveVector := fun i => x ⟨i.val,by omega⟩

variable {p : ℝ[X]} {m n d : ℕ} {U : Reg}

theorem degreeOutputs_nonempty (m d : ℕ) : (degreeOutputs m d).Nonempty :=
  ⟨_,0,by simp,⟨_,padded Program.start (Nat.zero_le m),initial.zero_mem⟩,rfl⟩

theorem degreeOutputs_mono (hm : m ≤ n) : degreeOutputs m d ⊆ degreeOutputs n d := by
  rintro _ ⟨p,hd,⟨V,hv,he⟩,rfl⟩
  exact ⟨p,hd,⟨V,padded hv hm,he⟩,rfl⟩

theorem individuallyExact.closed (h : individuallyExact U m) : individuallyClosed U m :=
  fun p hp => ⟨_,limit_const p,Eventually.of_forall fun _ => ⟨le_rfl,h p hp⟩⟩

theorem individuallyClosed.window (h : individuallyClosed U m) (hp : p ∈ U) :
    coefficients p ∈ closure (degreeOutputs m p.natDegree) := by
  obtain ⟨q,hq,he⟩ := h p hp
  exact mem_closure_of_tendsto hq.pack (he.mono fun n hn => ⟨q n,hn.1,hn.2,rfl⟩)

theorem firstWindow_continuous : Continuous firstWindow :=
  continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val,by omega⟩ : Fin 65)).continuous

theorem first_closure (hd : p.natDegree = 24)
    (hp : coefficients p ∈ closure (degreeOutputs 5 24)) : fiveRows p ∈ closure fiveImage := by
  let S : Set Ambient := {x | x 24 ≠ 0}
  have ho : IsOpen S :=
    isOpen_ne_fun (EuclideanSpace.proj (𝕜 := ℝ) (24 : Fin 65)).continuous continuous_const
  have hm : coefficients p ∈ S := by
    change p.coeff 24 ≠ 0
    rw [← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro he;rw [he,natDegree_zero] at hd;omega)
  apply map_mem_closure firstWindow_continuous (ho.inter_closure ⟨hm,hp⟩)
  rintro _ ⟨hq,q,hb,hv,rfl⟩
  exact ⟨q,natDegree_eq_of_le_of_coeff_ne_zero hb hq,hv,rfl⟩

theorem first_robust (hd : p.natDegree = 24) (hp : fiveRows p ∉ closure fiveImage)
    (N : RealNorm Ambient) :
    ∃ ε > (0:ℝ), ∀ m ≤ 5, ∀ V, Program initial m V →
      ∀ q ∈ V, q.natDegree ≤ 24 → ε ≤ N (coefficients p-coefficients q) := by
  have ht : coefficients p ∉ closure (degreeOutputs 5 24) := fun h => hp (first_closure hd h)
  have hh := (Metric.infDist_pos_iff_notMem_closure (degreeOutputs_nonempty _ _)).mp ht
  obtain ⟨a,_,ha,_,he⟩ := N.equiv_ambient
  refine ⟨_,mul_pos ha hh,fun m hm V hv q hq hb => ?_⟩
  have hw := Metric.infDist_le_dist_of_mem (x := coefficients p)
    (show coefficients q ∈ degreeOutputs 5 24 from ⟨q,hb,⟨V,padded hv hm,hq⟩,rfl⟩)
  rw [dist_eq_norm] at hw
  exact (mul_le_mul_of_nonneg_left hw ha.le).trans (he _).1

end
end StructureCompetition.PencilSelection
