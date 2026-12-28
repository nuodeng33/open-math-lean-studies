import Chapter10SelectCounts
import Chapter10SelectWall

/-! Restricting the seven exact packets to a subset of the three simple positions. -/
namespace StructureCompetition.Transition45.Retained
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

def pairIndex (s : Finset (Fin 3)) : Fin 3 :=
  if 2 ∉ s then 0 else if 1 ∉ s then 1 else 2

theorem pairIndex_unique : ∀ s t : Finset (Fin 3), s.card = 2 → t.card = 2 →
    pairIndex s = pairIndex t → s = t := by decide +kernel

variable {I : Mask}

def embed : Node I → Site
  | .inl (.inl s) => ordinary (pairIndex s.val)
  | .inl (.inr _) => contactSite
  | .inr i => mixed i.val

theorem embed_injective (I : Mask) : Function.Injective (embed (I:=I)) := by
  rintro ((s|⟨⟩)|i) ((t|⟨⟩)|j) h <;> simp [embed,ordinary,contactSite,mixed] at h ⊢
  · exact Subtype.ext (pairIndex_unique _ _ (Finset.mem_powersetCard.mp s.property).2
      (Finset.mem_powersetCard.mp t.property).2 h)
  · exact h

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    {p : P} {F : P × X → Y} {G : Set (P × X)} {D : P × X → ℝ}
    {y : Site → X} {W : P → Shape} {b : ∀ i, Tag i → P → X}

def restricted (b : ∀ i, Tag i → P → X) : ∀ i : Node I, Label i → P → X
  | .inl (.inl s) => b (ordinary (pairIndex s.val))
  | .inl (.inr _) => b contactSite
  | .inr i => b (mixed i.val)

theorem retain_packets [CompleteSpace X] (data : SevenData F G D p y W b) (i : Node I) :
    Packet F G p (y (embed i)) (restricted b i) (activeAt W i) (regularAt W i) := by
  rcases i with (s|u)|j
  · exact data.packet (ordinary (pairIndex s.val))
  · exact data.packet contactSite
  · exact data.packet (mixed j.val)

theorem retain_count [CompleteSpace X] (data : SevenData F G D p y W b)
    (I : Mask) {U : Set X} (hU : ∀ i, U ∈ 𝓝 (y i)) :
    ∃ E ⊆ U, IsOpen E ∧ (∀ i : Node I, y (embed i) ∈ E) ∧
      ∀ᶠ q in 𝓝 p, ∀ σ, signsAt I σ (W q) →
        (validFiber E F G q).Finite ∧ (validFiber E F G q).ncard = total I σ := by
  have inj : Function.Injective (fun i : Node I => y (embed i)) :=
    data.separate.comp (embed_injective I)
  obtain ⟨A,ha,_,h⟩ := in_neighborhoods inj (retain_packets data)
    (u:=fun _ => U) (fun i => hU (embed i)) (fun _ => ())
  refine ⟨⋃ i, A i, iUnion_subset (fun i => (ha i).2.2),
    isOpen_iUnion (fun i => (ha i).1), fun i => mem_iUnion.mpr ⟨i,(ha i).2.1⟩,?_⟩
  exact h.mono fun _ e σ side => ⟨(e σ side).1,(e σ side).2.1⟩

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {m : P × X → S} {k : P × X → ℝ} {U E : Set X} {σ : Signs}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Separation of the full fiber descends to an arbitrary restricted neighborhood. -/
theorem restrict_shapes (sub : E ⊆ U)
    (z : Zone U F G m k b σ p) (c : Counted U F G m k σ p) :
    (seen E F G m p).Finite ∧
    (seen E F G m p).ncard = (validFiber E F G p).ncard ∧
    ∀ a ∈ validFiber E F G p, k (p,a) ≠ 0 := by
  have incl : validFiber E F G p ⊆ validFiber U F G p := fun _ h => ⟨sub h.1,h.2⟩
  have inj : InjOn (fun x => m (p,x)) (validFiber U F G p) :=
    injOn_of_ncard_image_eq (c.2.1.trans z.count.symm) z.finite
  exact ⟨(z.finite.subset incl).image _, (inj.mono incl).ncard_image,
    fun _ h => c.2.2 _ (incl h)⟩

#print axioms retain_count
#print axioms restrict_shapes
end
end StructureCompetition.Transition45.Retained
