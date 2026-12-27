import Mark481

/-! The two closed marked subcomplexes in the auxiliary polyhedron. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V]

def face481 (x : V → ℝ) := Finset.univ.filter (fun i => 0 < x i)

@[simp] theorem mem_face481 {x : V → ℝ} {i : V} : i ∈ face481 x ↔ 0 < x i := by
  simp [face481]

theorem face_zero481 {x : V → ℝ} (h : normalized481 x) {i : V} (hi : i ∉ face481 x) :
    x i = 0 := le_antisymm (le_of_not_gt (mt mem_face481.mpr hi)) (h.1 i)

theorem face_ne481 {x : V → ℝ} (h : normalized481 x) : (face481 x).Nonempty := by
  by_contra hv
  have he : ∀ i, x i = 0 := fun i => face_zero481 h (fun e => hv ⟨i,e⟩)
  have v := h.2
  simp [he] at v

theorem face_sub481 {x y : V → ℝ} (q : face481 y ⊆ face481 x) :
    support481 y ⊆ support481 x :=
  fun _ h => mem_face481.mp (q (mem_face481.mpr h))

theorem semi_face481 (s : Finset V) : Semi (fun x : V → ℝ => face481 x = s) := by
  refine Semi.congr (P := fun x : V → ℝ => ∀ i, 0 < x i ↔ i ∈ s) ?_ ?_
  · exact Semi.all_finite fun i => (PMap.proj i).scalar.positive.iff (Semi.const _)
  intro x
  simp only [Finset.ext_iff,mem_face481]

variable (r : Mark481 V)

def body481 (b : Bool) := r.K ∩ r.g ⁻¹' side481 b

theorem closed_body481 (b : Bool) : IsClosed (body481 r b) := by
  apply r.continuous.preimage_isClosed_of_isClosed r.compact.isClosed
  cases b
  · exact isCompact_OmegaUnion.isClosed
  exact isCompact_DropLocusUnion.isClosed

theorem same_body481 {x : V → ℝ} {b : Bool} (hx : x ∈ body481 r b)
    {y : V → ℝ} (hy : normalized481 y) (hf : face481 y = face481 x) : y ∈ body481 r b := by
  have eq : support481 y = support481 x :=
    Set.Subset.antisymm (face_sub481 (le_of_eq hf)) (face_sub481 (le_of_eq hf.symm))
  have ky := r.faces x hx.1 y hy eq.subset
  exact ⟨ky,(r.same x hx.1 y ky eq.symm b).mp hx.2⟩

theorem face_body481 {x : V → ℝ} {b : Bool} (hx : x ∈ body481 r b)
    {y : V → ℝ} (hy : normalized481 y) (hf : face481 y ⊆ face481 x) : y ∈ body481 r b := by
  let f : ℝ → V → ℝ := fun t i => t * x i + (1-t) * y i
  have hh := r.simplex x hx.1
  have h : Ioc (0:ℝ) 1 ⊆ f ⁻¹' body481 r b := by
    intro t ht
    have b0 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    refine same_body481 r hx (y:=f t) ⟨?_,?_⟩ ?_
    · intro i
      exact add_nonneg (mul_nonneg ht.1.le (hh.1 i)) (mul_nonneg b0 (hy.1 i))
    · simp only [f,Finset.sum_add_distrib,←Finset.mul_sum,hh.2,hy.2]
      ring
    ext i
    rw [mem_face481,mem_face481]
    constructor
    · intro u
      by_contra v
      have n : i ∉ face481 x := mt mem_face481.mp v
      have e := face_zero481 hy (fun a => n (hf a))
      simp [f,e,face_zero481 hh n] at u
    intro a
    exact add_pos_of_pos_of_nonneg (mul_pos ht.1 a) (mul_nonneg b0 (hy.1 i))
  have h' := closure_minimal h ((closed_body481 r b).preimage (show Continuous f by unfold f;fun_prop))
  rw [closure_Ioc zero_ne_one] at h'
  have m : f 0 ∈ body481 r b := h' (left_mem_Icc.mpr zero_le_one)
  simpa [f] using m

theorem exact_body481 (b : Bool) : r.g '' body481 r b = side481 b := by
  ext P
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx.2
  intro h
  obtain ⟨x,hx,e⟩ := r.cover b h
  exact ⟨x,⟨hx,show r.g x ∈ side481 b by rwa [e]⟩,e⟩

def bary481 (P : Plane) : V → ℝ :=
  Classical.choose (show ∃ x ∈ r.K, r.g x = P.val from r.cover false P.property)

theorem bary_spec481 (P : Plane) : bary481 r P ∈ r.K ∧ r.g (bary481 r P) = P.val :=
  Classical.choose_spec (show ∃ x ∈ r.K, r.g x = P.val from r.cover false P.property)

theorem bary_body481 (P : Plane) : bary481 r P ∈ body481 r false :=
  ⟨(bary_spec481 r P).1,show r.g (bary481 r P) ∈ OmegaUnion by
    rw [(bary_spec481 r P).2];exact P.property⟩

theorem bary_simplex481 (P : Plane) : normalized481 (bary481 r P) :=
  r.simplex _ (bary_spec481 r P).1

theorem continuous_bary481 : Continuous (bary481 r) := by
  let _ : CompactSpace r.K := isCompact_iff_compactSpace.mp r.compact
  let g : r.K → Mat33 := fun x => r.g x.val
  have cg : Continuous g := continuousOn_iff_continuous_domRestrict.mp r.continuous
  have ig : Function.Injective g :=
    fun a b e => Subtype.ext (r.inj a.property b.property e)
  let f : Plane → r.K := fun P => ⟨bary481 r P,(bary_spec481 r P).1⟩
  have cf : Continuous f := by
    apply (cg.isClosedEmbedding ig).isEmbedding.continuous_iff.mpr
    rw [show g ∘ f = Subtype.val from funext fun P => (bary_spec481 r P).2]
    exact continuous_subtypeVal
  exact continuous_subtypeVal.comp cf

#print axioms same_body481
#print axioms face_body481
#print axioms exact_body481
#print axioms continuous_bary481
end
end MultiplicationBudget.DropUnion.Twisted481
