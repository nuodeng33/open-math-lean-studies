module

public import LogRank.RelationPencil
public import LogRank.ProductMoment
public import LogRank.RealMenuCriterion

/-!
A real seed with few parameters may take arbitrarily many distinct
values. The multiplication-space deficit produces one nonzero support
which admits a small menu for the original columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank

open ProductGrowth Matrix Relations Finset Sparse

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {g H k q : ℕ} {S : Space X}

def columns (f : X → Y → Bool) : Space X :=
  Submodule.span ℝ (Set.range (bitMatrix f).col)

omit [Fintype X] [Fintype Y] in
theorem dim_columns (f : X → Y → Bool) : dim (columns f) = (bitMatrix f).rank :=
  finrank_span_range_col _

/-- A fraction at least 1/g of the nominal product dimension is lost. -/
def Deficit (f : X → Y → Bool) (S : Space X) (g : ℕ) : Prop :=
  g * dim (columns f * S) + (bitMatrix f).rank * dim S ≤ g * ((bitMatrix f).rank * dim S)

theorem Deficit.library (h : Deficit f S g)
    (hp : 0 < dim S) (hg : 0 < g) (hr : height (bitMatrix f).rank ≤ H)
    (hg' : g ≤ H) (hs : Encoded S H) :
    ∃ w ∈ S, w ≠ 0 ∧
      Library (Thin f (retain (2*g) (bitMatrix f).rank)) (supp w) (2^(64*H^3)) := by
  classical
  let r := (bitMatrix f).rank
  obtain ⟨c,_,hc⟩ := code_columns (bitMatrix f)
  let v := (bitMatrix f).col ∘ c
  have hv (i) : v i ∈ columns f := Submodule.subset_span (Set.mem_range_self _)
  have ht := Nat.mul_le_mul_left g (Relations.dimension v S (columns f) hv)
  rw [Nat.mul_add] at ht
  unfold Deficit at h
  have hh : r*dim S ≤ g * Module.finrank ℝ (Kernel v S) :=
    Nat.le_of_add_le_add_left (h.trans ht)
  obtain ⟨w,hw,he⟩ := specialize v S hp hh
  obtain ⟨p,hp',z,B,hd,hB⟩ := hs.pencil v
  have hz (i : ↥(supp w.val)) : r ≤ g*(Ridge.dictionary B (z i.val)).rank := by
    rw [hB,rank_equations]
    exact he _ ((mem_supp _ _).mp i.property)
  have hcost := kernel_budget hr hg' (le_rfl : 2^H ≤ 2^H) ((Fintype.card_fin p).trans_le hp')
  have hm := kernel_menu hg c hc B (fun i : ↥(supp w.val) => z i.val) hd hcost hz (supp w.val)
    (fun y hy => ⟨⟨y,hy⟩,by rw [hB]; exact equations_vanish v S y⟩)
  exact ⟨w.val,w.property,fun eq => hw (Subtype.ext eq),hm.weaken (fun _ ha => ha) hcost.le⟩

theorem Deficit.menu (h : Deficit f S g)
    (hp : 0 < dim S) (hg : 0 < g) (hr : height (bitMatrix f).rank ≤ H)
    (hg' : g ≤ H) (hs : Encoded S H) :
    ∃ w ∈ S, w ≠ 0 ∧
      realMenuError (strip f (supp w)) (retain (2*g) (bitMatrix f).rank) (2^(64*H^3)) = 0 := by
  obtain ⟨w,hw,hz,hl⟩ := h.library hp hg hr hg' hs
  refine ⟨w,hw,hz,(realMenu_zero_iff _ _ (Nat.two_pow_pos _)).mpr ?_⟩
  exact hl.pull_thin (Subtype.val : ↥(supp w) → X) id (fun u => u.property)

omit [Fintype X] in
theorem Library.big {T : Finset X} {P : Finset X → Prop} (h : Library P T k)
    (ht : T.Nonempty) :
    ∃ U, P U ∧ T.card ≤ k*U.card := by
  classical
  obtain ⟨F,hF,hP,hc⟩ := h
  obtain ⟨x,hx⟩ := ht
  obtain ⟨W,hW,_⟩ := hc x hx
  obtain ⟨U,hU,hm⟩ := F.exists_max_image Finset.card ⟨W,hW⟩
  have hh : T ⊆ F.biUnion id := fun x hx => Finset.mem_biUnion.mpr (hc x hx)
  refine ⟨U,hP _ hU,(card_le_card hh).trans ?_⟩
  exact (card_biUnion_le_card_mul F id U.card hm).trans (Nat.mul_le_mul_right _ hF)

end LogRank
