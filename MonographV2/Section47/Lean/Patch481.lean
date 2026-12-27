import Face481

/-! A simplex with k+1 positive barycentric coordinates has a chart
obtained by eliminating a chosen coordinate. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V]

structure Coord481 (s : Finset V) (k : ℕ) where
  a : V
  mem : a ∈ s
  e : Fin k ≃ ↥(s.erase a)

def coord481 (s : Finset V) (k : ℕ) (h : s.card=k+1) : Coord481 s k := by
  have ne := Finset.card_pos.mp (show 0 < s.card by omega)
  let a := Classical.choose ne
  have ha : a ∈ s := Classical.choose_spec ne
  refine ⟨a,ha,(Fintype.equivFinOfCardEq ?_).symm⟩
  rw [Fintype.card_coe,Finset.card_erase_of_mem ha,h,Nat.add_sub_cancel]

def patch481 (k : ℕ) := {z : Fin k → ℝ | (∀ i, 0 < z i) ∧ ∑ i, z i < 1}

theorem open_patch481 (k : ℕ) : IsOpen (patch481 k) := by
  unfold patch481
  rw [Set.ofPred_and,Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (by fun_prop) continuous_const)

namespace Coord481
variable {s : Finset V} {k : ℕ} (c : Coord481 s k)

def take : (V → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun x i := x (c.e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fill (z : Fin k → ℝ) (i : V) : ℝ :=
  if h : i ∈ s.erase c.a then z (c.e.symm ⟨i,h⟩)
  else if i = c.a then 1-∑ j, z j else 0

omit [Fintype V] in
theorem continuous_fill : Continuous c.fill := by
  apply continuous_pi
  intro i
  unfold fill
  split_ifs <;> fun_prop

omit [Fintype V] in
theorem take_fill (z : Fin k → ℝ) : c.take (c.fill z) = z := by
  ext i
  change c.fill z (c.e i).val = _
  rw [fill,dite_eq_left (c.e i).property]
  exact congrArg z (c.e.symm_apply_apply i)

theorem total (x : V → ℝ) (hx : ∀ i ∉ s, x i=0) :
    ∑ i, x i = (∑ j, c.take x j) + x c.a := by
  have r : ∑ j, c.take x j = ∑ i ∈ s.erase c.a, x i := by
    rw [Finset.sum_subtype (s.erase c.a) (fun i => Iff.rfl)]
    exact Fintype.sum_equiv c.e _ _ (fun _ => rfl)
  rw [r,Finset.sum_erase_add _ x c.mem]
  exact (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hx i hi)).symm

omit [Fintype V] in
theorem fill_out (z : Fin k → ℝ) (i : V) (hi : i ∉ s) : c.fill z i = 0 := by
  have ne : i ≠ c.a := fun h => hi (h ▸ c.mem)
  simp [fill,hi,ne]

omit [Fintype V] in
theorem fill_pos {z : Fin k → ℝ} (hz : z ∈ patch481 k) (i : V) (hi : i ∈ s) :
    0 < c.fill z i := by
  by_cases e : i = c.a
  · subst i
    simp [fill,hz.2]
  rw [fill,dite_eq_left (Finset.mem_erase.mpr ⟨e,hi⟩)]
  exact hz.1 _

theorem filled {z : Fin k → ℝ} (hz : z ∈ patch481 k) :
    normalized481 (c.fill z) ∧ face481 (c.fill z) = s := by
  have h (i : V) : i ∉ s → c.fill z i = 0 := c.fill_out z i
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    by_cases hi : i ∈ s
    · exact (c.fill_pos hz i hi).le
    exact (h i hi).ge
  · rw [c.total _ h,c.take_fill,show c.fill z c.a = 1-∑ j,z j by simp [fill]]
    ring
  ext i
  rw [mem_face481]
  exact ⟨fun a => Classical.byContradiction fun b => a.ne' (h i b), c.fill_pos hz i⟩

theorem took {x : V → ℝ} (hx : normalized481 x) (e : face481 x = s) :
    c.take x ∈ patch481 k ∧ c.fill (c.take x) = x := by
  have h (i : V) (hi : i ∉ s) : x i=0 := face_zero481 hx (by rwa [e])
  have ha : 0 < x c.a := mem_face481.mp (e.symm ▸ c.mem)
  have eq := (c.total x h).symm.trans hx.2
  refine ⟨⟨?_,by linarith⟩,?_⟩
  · intro i
    exact (mem_face481 (x:=x) (i:=(c.e i).val)).mp (show (c.e i).val ∈ face481 x by
      rw [e];exact Finset.mem_of_mem_erase (c.e i).property)
  ext i
  by_cases hi : i ∈ s
  swap
  · rw [c.fill_out _ _ hi,h i hi]
  by_cases hia : i = c.a
  · subst i
    rw [show c.fill (c.take x) c.a = 1-∑ j,c.take x j by simp [fill]]
    linarith
  have hh := Finset.mem_erase.mpr ⟨hia,hi⟩
  rw [fill,dite_eq_left hh]
  exact congrArg (fun j : ↥(s.erase c.a) => x j.val) (c.e.apply_symm_apply ⟨i,hh⟩)

#print axioms take_fill
#print axioms filled
#print axioms took
end Coord481
end
end MultiplicationBudget.DropUnion.Twisted481
