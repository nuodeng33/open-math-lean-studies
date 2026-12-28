import StructureCompetition.Transition45.Indicator
import Mathlib.Data.Finset.Powerset

/-! Local counts indexed by the retained finite positions. -/

namespace StructureCompetition.Transition45.Retained
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

open Set Filter Topology
abbrev Mask := Finset (Fin 3)
abbrev Node (I : Mask) := (↥(I.powersetCard 2) ⊕ Unit) ⊕ ↥I

def Label {I : Mask} : Node I → Type
  | .inl _ => Unit
  | .inr _ => Bool

instance {I : Mask} (i : Node I) : Fintype (Label i) := by
  cases i <;> unfold Label <;> infer_instance

variable {P : Type*} {I : Mask}

def allowed (W : P → Shape) : Node I → P → Prop
  | .inl (.inl _), _ => True
  | .inl (.inr _), q => 0 < W q 0
  | .inr i, q => 0 < W q i.val.succ

def activeAt (W : P → Shape) (i : Node I) (q : P) (_ : Label i) := allowed W i q

def regularAt (W : P → Shape) : Node I → P → Prop
  | .inl _, _ => True
  | .inr i, q => W q i.val.succ ≠ 0

def signsAt (I : Mask) (σ : Signs) (x : Shape) : Prop :=
  (if σ 0 then 0 < x 0 else x 0 < 0) ∧
  ∀ i : ↥I, if σ i.val.succ then 0 < x i.val.succ else x i.val.succ < 0

def total (I : Mask) (σ : Signs) : ℕ :=
  I.card.choose 2 + (if σ 0 then 1 else 0) +
    2 * ∑ i ∈ I, (if σ i.succ then 1 else 0)

theorem signsAt.regular {W : P → Shape} {p : P} {σ : Signs} (h : signsAt I σ (W p)) :
    regularRegion (regularAt (I:=I) W) p := by
  rintro (i|i)
  · exact trivial
  have s := h.2 i
  split at s
  · exact s.ne'
  exact s.ne

private theorem positive_side {s : Bool} {v : ℝ}
    (h : if s then 0 < v else v < 0) : 0 < v ↔ s = true := by
  cases s
  · simp at h
    simp [not_lt_of_ge h.le]
  · simpa using h

theorem signsAt.count {W : P → Shape} {p : P} {σ : Signs} (h : signsAt I σ (W p)) :
    visibleCount (visible (activeAt (I:=I) W)) p = total I σ := by
  have one (i : ↥(I.powersetCard 2)) :
      visibleCount (activeAt (I:=I) W (.inl (.inl i))) p = 1 := by
    change visibleCount (fun _ : P => fun _ : Unit => True) p = _
    simp [visible_const]
  have diag (i : Unit) :
      visibleCount (activeAt (I:=I) W (.inl (.inr i))) p = if σ 0 then 1 else 0 := by
    change visibleCount (fun q : P => fun _ : Unit => 0 < W q 0) p = _
    rw [visible_const]
    simp [positive_side h.1]
  have two (i : ↥I) :
      visibleCount (activeAt (I:=I) W (.inr i)) p = 2*(if σ i.val.succ then 1 else 0) := by
    change visibleCount (fun q : P => fun _ : Bool => 0 < W q i.val.succ) p = _
    rw [visible_const]
    simp [positive_side (h.2 i)]
  rw [visible_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [one, diag, two, total, Finset.mul_sum]
  simp [Finset.card_powersetCard]
  exact Finset.sum_attach I (fun x => if σ x.succ then (2:ℕ) else 0)

variable {X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Zero Y]
    {p : P} {F : P × X → Y} {G : Set (P × X)}
    {y : Node I → X} {W : P → Shape} {b : ∀ i : Node I, Label i → P → X}

/-- The exact conditional local theorem applies only to retained nodes.
No sheet or sign condition is imposed at an omitted finite position. -/
theorem in_neighborhoods (inj : Function.Injective y)
    (tests : ∀ i, Packet F G p (y i) (b i) (activeAt W i) (regularAt W i))
    {u : Node I → Set X} (hu : ∀ i, u i ∈ 𝓝 (y i))
    {S : Type*} (m : P × X → S) :
    ∃ A : Node I → Set X, (∀ i, IsOpen (A i) ∧ y i ∈ A i ∧ A i ⊆ u i) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      ∀ᶠ q in 𝓝 p, ∀ σ, signsAt I σ (W q) →
        (validFiber (⋃ i, A i) F G q).Finite ∧
        (validFiber (⋃ i, A i) F G q).ncard = total I σ ∧
        (Distinct m (label b) (visible (activeAt W)) q →
          (seen (⋃ i, A i) F G m q).Finite ∧ (seen (⋃ i, A i) F G m q).ncard = total I σ) := by
  obtain ⟨A,ha,hd,h⟩ := Packet.simultaneous inj tests hu
  refine ⟨A,ha,hd,?_⟩
  filter_upwards [h.count,h.shape_count m] with q hc hm
  intro σ side
  rw [← side.count]
  exact ⟨(hc side.regular).1,(hc side.regular).2,hm side.regular⟩

def pick (n : ℕ) : Signs :=
  ![decide (n%2 = 1), decide (2 ≤ n), decide (4 ≤ n), decide (6 ≤ n)]

theorem one_table : ∀ n : Fin 4, total {0} (pick n.val) = n.val := by decide +kernel

theorem three_table : ∀ n : Fin 8, total Finset.univ (pick n.val) = 3+n.val := by
  decide +kernel

theorem all_eleven (n : Fin 11) : ∃ I : Mask, ∃ σ : Signs, total I σ = n.val := by
  by_cases h : n.val < 4
  · exact ⟨{0},_,one_table ⟨n.val,h⟩⟩
  let k : Fin 8 := ⟨n.val-3, by omega⟩
  refine ⟨Finset.univ, pick k.val, (three_table k).trans ?_⟩
  dsimp [k]
  omega

#print axioms in_neighborhoods
#print axioms all_eleven
end
end StructureCompetition.Transition45.Retained
