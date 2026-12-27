module

public import StructureCompetition.StableCore.CoreEquivalence

public import RA18.ExcessGraph
public import RA18.ExcessEscape
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! The stable core and the robust locus both consist precisely of the strict winners. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open StructureCompetition
open scoped Classical Matrix.Norms.Elementwise
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


def below (t : ℝ) (ι : Type) [Fintype ι] (r : ℕ) : Prop :=
  ∀ d ∈ Domain ι r t, ∃ S : Choice ι r, ¬ loss d.1 d.2 S.val

theorem below_minimum (hm : Minimum A w) : below (∑ i, w i) ι r := by
  rintro ⟨B,v⟩ ⟨ha,hv,ht⟩
  by_contra! h
  exact ht.not_ge (hm.least B v ha hv (fun I hi => h ⟨I,hi⟩))

variable {t : ℝ}

theorem all_stable (hb : below t ι r) {d} (hd : d ∈ Domain ι r t) :
    d ∈ output ι r t '' stableCore (output ι r t) := by
  obtain ⟨S,hs⟩ := hb d hd
  exact strict_lift hd hs

theorem in_locus (hb : below t ι r) {S : Choice ι r} (x : Fiber t S)
    (h : (⟨S,x⟩ : Program ι r t) ∈ openLocus (output ι r t)) :
    x.val ∈ interior (Fiber t S) := by
  let f := output ι r t
  let V := Set.range (Sigma.mk (β := fun J : Choice ι r => ↥(Fiber t J)) S : ↥(Fiber t S) → Program ι r t)
  have hv : IsOpen V := isClopen_range_sigmaMk.isOpen
  have hh : f '' V ∈ 𝓝[closure (Set.range f)] x.val :=
    h _ (hv.mem_nhds ⟨x,rfl⟩)
  have hc : closure (Set.range f) ∈ 𝓝 x.val := by
    refine Filter.mem_of_superset ((open_domain (ι:=ι) (r:=r) t).mem_nhds x.property.1) ?_
    intro d hd
    exact subset_closure (Set.image_subset_range _ _ (all_stable hb hd))
  rw [nhdsWithin_eq_nhds.mpr hc] at hh
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hh ?_)
  rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
  exact y.property

theorem interior_strict (S : Choice ι r) (x : Fiber t S)
    (h : x.val ∈ interior (Fiber t S)) : ¬ loss x.val.1 x.val.2 S.val := by
  obtain ⟨ha,hw,ht⟩ := x.property.1
  let f : ℝ → Space ι r := fun s => (x.val.1,drift x.val.2 x.val.2 s)
  have hf : Continuous f := by unfold f drift; fun_prop
  have ht' : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 x.val) := by
    have h₀ : f 0 = x.val := by
      change (_,drift x.val.2 x.val.2 0) = _
      rw [show drift x.val.2 x.val.2 0 = x.val.2 by ext; simp [drift]]
    simpa only [h₀] using (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hh : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), f s ∈ Fiber t S :=
    ht' (mem_interior_iff_mem_nhds.mp h)
  obtain ⟨s,hs,he⟩ := (small_positive.and hh).exists
  rintro ⟨z,hz,hg⟩
  have h₁ := (raise_cost x.val.1 x.val.2 z s).symm.trans_le (he.2 z)
  have h₂ := mul_lt_mul_of_pos_right (show (1:ℝ) < 1+s by linarith) (cost_pos ha hw hz)
  exact h₂.not_ge (by simpa only [one_mul] using h₁.trans (sub_nonpos.mp hg))

theorem exact_core (hb : below t ι r) :
    let f := output ι r t
    stableCore f = robustLocus f ∧
      robustLocus f = {p | ¬ loss (f p).1 (f p).2 p.1.val} := by
  intro f
  have hr : stableCore f ⊆ robustLocus f := by
    rintro ⟨S,x⟩ hx
    exact robust_selector x (in_locus hb x (stableCore_subset_openLocus _ hx))
  refine ⟨Set.Subset.antisymm hr (robustLocus_subset_stableCore f),?_⟩
  ext p
  obtain ⟨S,x⟩ := p
  constructor
  · intro h
    exact interior_strict S x (in_locus hb x (robustLocus_subset_openLocus _ h))
  intro h
  have hv : x.val ∈ interior (Domain ι r t ∩ Region r S.val) := by
    rw [interior_inter,(open_domain t).interior_eq]
    exact ⟨x.property.1,interior_of_strict S.val h⟩
  exact robust_selector x hv

end RA18.Weight.Excess
