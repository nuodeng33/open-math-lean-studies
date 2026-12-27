import Patch481

/-! Exact images of marked open simplices and their dimension lower bound. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V]

variable (r : Mark481 V)

def cellGraph481 (s : Finset V) :=
  {z : Mat33 × (V → ℝ) | (z.2 ∈ r.K ∧ r.g z.2 = z.1) ∧ face481 z.2 = s}

def cell481 (s : Finset V) :=
  LinearMap.fst ℝ Mat33 (V → ℝ) '' cellGraph481 r s

theorem mem_cell481 (s : Finset V) (P : Mat33) :
    P ∈ cell481 r s ↔ ∃ x ∈ r.K, r.g x = P ∧ face481 x = s := by
  constructor
  · rintro ⟨⟨Q,x⟩,⟨⟨hx,e⟩,hs⟩,h⟩
    exact ⟨x,hx,e.trans h,hs⟩
  rintro ⟨x,hx,e,hs⟩
  exact ⟨(P,x),⟨⟨hx,e⟩,hs⟩,rfl⟩

theorem semi_cellGraph481 (s : Finset V) : Semi (fun z => z ∈ cellGraph481 r s) :=
  (r.graph.preimage (PMap.snd.prod PMap.fst)).and ((semi_face481 s).preimage PMap.snd)

theorem semi_cell481 (s : Finset V) : Semi (fun z => z ∈ cell481 r s) :=
  semi_image (semi_cellGraph481 r s) (PMap.linear (LinearMap.fst ℝ Mat33 (V → ℝ)))

theorem dimension_cell481 {x : V → ℝ} (hx : x ∈ r.K)
    {s : Finset V} (hf : face481 x = s) {k : ℕ} (h : s.card = k+1) :
    k ≤ dimension (cell481 r s) := by
  let c := coord481 s k h
  let L := c.take.comp (LinearMap.snd ℝ Mat33 (V → ℝ))
  have n : (patch481 k).Nonempty := ⟨c.take x,(c.took (r.simplex _ hx) hf).1⟩
  have sub : patch481 k ⊆ L '' cellGraph481 r s := by
    intro z hz
    obtain ⟨hy,eq⟩ := c.filled hz
    have mem := r.faces x hx (c.fill z) hy (face_sub481 (le_of_eq (eq.trans hf.symm)))
    exact ⟨(r.g (c.fill z),c.fill z),⟨⟨mem,rfl⟩,eq⟩,c.take_fill z⟩
  have low : ShowsDim (cellGraph481 r s) k :=
    ⟨L,n.mono (interior_maximal sub (open_patch481 k))⟩
  refine low.le.trans (dimension_unique_fiber_le (semi_cell481 r s)
    (semi_cellGraph481 r s) (by exact Set.Subset.rfl) ?_)
  intro P a ha b hb
  exact r.inj ha.1.1 hb.1.1 (ha.1.2.trans hb.1.2.symm)

theorem cell_side481 {x : V → ℝ} {b : Bool} (hx : x ∈ body481 r b) :
    cell481 r (face481 x) ⊆ side481 b := by
  intro P h
  obtain ⟨y,hy,rfl,e⟩ := (mem_cell481 r _ _).mp h
  exact (same_body481 r hx (r.simplex y hy) e).2

theorem face_bound481 {x : V → ℝ} {b : Bool} (hx : x ∈ body481 r b) :
    (face481 x).card ≤ dimension (side481 b) + 1 := by
  have ne := Finset.card_pos.mpr (face_ne481 (r.simplex x hx.1))
  have h : (face481 x).card - 1 ≤ dimension (cell481 r (face481 x)) :=
    dimension_cell481 r hx.1 rfl (by omega)
  have d := h.trans (dimension_subset_le (cell_side481 r hx))
  omega

def planeOf481 (x : body481 r false) : Plane :=
  ⟨r.g x.val,x.property.2⟩

theorem bary_planeOf481 (x : body481 r false) :
    bary481 r (planeOf481 r x) = x.val :=
  r.inj (bary_spec481 r _).1 x.property.1 (bary_spec481 r _).2

theorem continuous_planeOf481 : Continuous (planeOf481 r) := by
  have h : Continuous (fun x : body481 r false => r.g x.val) :=
    r.continuous.comp_continuous continuous_subtypeVal (fun x => x.property.1)
  exact h.subtype_mk _

theorem bary_drop481 (P : Plane) :
    bary481 r P ∈ body481 r true ↔ P.val ∈ DropLocusUnion := by
  change (_ ∧ r.g (bary481 r P) ∈ DropLocusUnion) ↔ _
  rw [(bary_spec481 r P).2,and_iff_right (bary_spec481 r P).1]

theorem bary_injective481 : Function.Injective (bary481 r) := by
  intro P Q eq
  exact Subtype.ext ((bary_spec481 r P).2.symm.trans ((congrArg r.g eq).trans (bary_spec481 r Q).2))

#print axioms semi_cell481
#print axioms dimension_cell481
#print axioms face_bound481
#print axioms bary_planeOf481
#print axioms continuous_planeOf481
#print axioms bary_drop481
#print axioms bary_injective481
end
end MultiplicationBudget.DropUnion.Twisted481
