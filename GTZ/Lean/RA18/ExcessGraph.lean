module

public import StructureCompetition.StableCore.CoreEquivalence

public import RA18.ExcessOpen
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! The actual successful pairs of data and row choice form the presentation domain. Its stable components preserve the selected rows. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open StructureCompetition
open scoped Classical Matrix.Norms.Elementwise
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


abbrev Choice (ι : Type) (r : ℕ) := {S : Finset ι // S.card = r}

def Fiber (t : ℝ) (S : Choice ι r) : Set (Space ι r) :=
  Domain ι r t ∩ Region r S.val

abbrev Program (ι : Type) [Fintype ι] (r : ℕ) (t : ℝ) :=
  Σ S : Choice ι r, ↥(Fiber t S)

def output (ι : Type) [Fintype ι] (r : ℕ) (t : ℝ) : Program ι r t → Space ι r :=
  fun p => p.2.val

variable {t : ℝ}

theorem continuous_output : Continuous (output ι r t) :=
  continuous_sigma_iff.mpr fun _ => continuous_subtypeVal

theorem open_selector {S : Choice ι r} (x : Fiber t S) (h : x.val ∈ interior (Fiber t S)) :
    (⟨S,x⟩ : Program ι r t) ∈ openLocus (output ι r t) := by
  intro V hv
  have hq : Continuous (Sigma.mk (β := fun J : Choice ι r => ↥(Fiber t J)) S : ↥(Fiber t S) → Program ι r t) := continuous_sigmaMk
  have hy : (Sigma.mk (β := fun J : Choice ι r => ↥(Fiber t J)) S : ↥(Fiber t S) → Program ι r t) ⁻¹' V ∈ 𝓝 x :=
    (hq.tendsto x) hv
  rw [nhds_subtype_eq_comap,mem_comap] at hy
  obtain ⟨U,hu,hs⟩ := hy
  refine mem_nhdsWithin_of_mem_nhds
    (Filter.mem_of_superset (inter_mem hu (mem_interior_iff_mem_nhds.mp h)) ?_)
  intro d hd
  exact ⟨⟨S,⟨d,hd.2⟩⟩,hs (show (⟨d,hd.2⟩ : Fiber t S) ∈ _ from hd.1),rfl⟩

theorem robust_selector {S : Choice ι r} (x : Fiber t S) (h : x.val ∈ interior (Fiber t S)) :
    (⟨S,x⟩ : Program ι r t) ∈ robustLocus (output ι r t) := by
  let G : Set ↥(Fiber t S) := Subtype.val ⁻¹' interior (Fiber t S)
  have hg : IsOpen G := isOpen_interior.preimage continuous_subtypeVal
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((isOpenMap_sigmaMk (i := S) G hg).mem_nhds ⟨x,h,rfl⟩) ?_)
  rintro _ ⟨y,hy,rfl⟩
  exact open_selector y hy

theorem strict_lift {S : Choice ι r} {d : Space ι r} (hd : d ∈ Domain ι r t)
    (hs : ¬ loss d.1 d.2 S.val) :
    d ∈ output ι r t '' stableCore (output ι r t) := by
  have hi : d ∈ interior (Fiber t S) := by
    rw [Fiber,interior_inter,(open_domain t).interior_eq]
    exact ⟨hd,interior_of_strict S.val hs⟩
  let u : Fiber t S := ⟨d,interior_subset hi⟩
  exact ⟨⟨S,u⟩,robustLocus_subset_stableCore _ (robust_selector u hi),rfl⟩

theorem one_label (c : ConnectedComponents (stableCore (output ι r t))) :
    ∃ S : Choice ι r, closedAttainable
        (fun k => output ι r t '' stableComponentSet (output ι r t) k) c ⊆
      closedAttainable (fun J : Choice ι r => Region r J.val) S := by
  obtain ⟨⟨S,x⟩,hx⟩ := stableComponentSet_nonempty (output ι r t) c
  have he := (isConnected_stableComponentSet (output ι r t) c).isPreconnected.subset_isClopen
    isClopen_range_sigmaMk ⟨⟨S,x⟩,hx,x,rfl⟩
  refine ⟨S,closure_mono ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨y,rfl⟩ := he hp
  exact y.property.2

end RA18.Weight.Excess
