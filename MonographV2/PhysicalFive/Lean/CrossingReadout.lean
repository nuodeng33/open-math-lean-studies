import CrossingCubic
import StructureCompetition.Physical45.PhysicalRoot

/-! The ten actual coefficients can be recovered without discarding
the movable low layer. Every strict root then supplies a seven-gate program. -/
namespace MF25.Crossing44
open StructureCompetition Physical45 Transition45 Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 4800

theorem put_entry (y : Center) (w : Cubic) (k : ℕ) :
    entry y.a y.b y.c k (make (y.put w)) =
      if h : k % 4 = 3 ∧ k / 4 < 10 then w ⟨k / 4,h.2⟩ else 0 := by
  rw [y.put_make,map_sum]
  have hval (i : Fin 10) : entry y.a y.b y.c k (y.lift i) =
      if k = 4*i.val + 3 then 1 else 0 :=
    entry_block _ _ _ _ _ _ (by decide) (by omega)
  simp only [map_smul,smul_eq_mul,hval]
  split
  next h =>
    rw [Finset.sum_eq_single (⟨k/4,h.2⟩ : Fin 10)]
    · rw [ite_eq_left (by simp only; omega),mul_one]
    · intro j _ ne
      have bad : k ≠ 4*j.val+3 := by
        intro he
        apply ne
        apply Fin.ext
        simp only
        omega
      rw [ite_eq_right bad,mul_zero]
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro j _
    rw [ite_eq_right (show k ≠ 4*j.val+3 by omega),mul_zero]

theorem cross_active (y : Center) {τ : ℝ} (ht : τ ≠ 0) (w : Cubic) :
    active y.a y.b y.c τ (ordinaryCross y τ w) = nil w := by
  funext i
  let k := Physical45.slot i
  have zero := congrFun (y.active_origin τ) i
  change entry y.a y.b y.c k y.origin / τ^(k % 4) = 0 at zero
  change entry y.a y.b y.c k (ordinaryCross y τ w) / τ^(k % 4) =
    if h : k % 4 = 3 ∧ k / 4 < 10 then w ⟨k / 4,h.2⟩ else 0
  rw [ordinaryCross,map_add,add_div,zero,zero_add,map_smul,smul_eq_mul,put_entry]
  split
  next h => rw [show τ^(k % 4) = τ^3 by rw [h.1],mul_div_cancel_left₀ _ (pow_ne_zero _ ht)]
  rw [mul_zero,zero_div]

theorem nil_split (w : Cubic) (x : Transition45.Shape) :
    active_split (nil (layer w x)) = ((along0 w).2,x) := by
  apply Prod.ext
  · funext i
    let k := Physical45.slot (otherSlot i)
    have high : k % 4 = 3 → 4 ≤ k / 4 := by
      intro h
      by_contra! bad
      let j : Fin 4 := ⟨k/4,bad⟩
      have eq : Physical45.slot (otherSlot i) = Physical45.slot (cubicSlot j) :=
        calc
          _ = 4*j.val+3 := by change k = 4*(k/4)+3; omega
          _ = _ := (cubic_slot j).symm
      have collision := slot_injective eq
      have wrong : (Sum.inl i : Fin 35 ⊕ Fin 4) = Sum.inr j := active_slots.1 collision
      cases wrong
    change nil (layer w x) (otherSlot i) = nil w (otherSlot i)
    unfold nil
    split
    next h => exact layer_high w x (high h.1)
    rfl
  funext i
  change nil (layer w x) (cubicSlot i) = x i
  unfold nil
  have hs : Physical45.slot (cubicSlot i) = 4*i.val+3 := cubic_slot i
  split
  next h =>
    have idx : (⟨Physical45.slot (cubicSlot i) / 4,h.2⟩ : Fin 10) = lowIndex i := by
      apply Fin.ext
      change Physical45.slot (cubicSlot i) / 4 = i.val
      omega
    rw [idx]
    exact congrFun (layer_low w x) i
  next h => omega

theorem read_low (y : Center) {τ : ℝ} (ht : τ ≠ 0) (w : Cubic) (x : Transition45.Shape) :
    (active_split (active y.a y.b y.c τ (make (edge y τ w x)))).2 = x := by
  rw [edge,make_cross,cross_active _ ht,nil_split]

theorem independent_crossings (y : Center) {τ : ℝ} (ht : τ ≠ 0) (w : Cubic) :
    Function.Injective (edge y τ w) := by
  intro x z eq
  apply Eq.trans (read_low y ht w x).symm
  rw [eq,read_low _ ht]

theorem program_at_cross (y : Center) {τ : ℝ} (ht : τ ≠ 0)
    (w : Cubic) (hw : w 9 = 4) (z : Marks45.Chart) (hs : Marks45.Strict z)
    (hz : Marks45.model (y.tableAt τ) z = nil w) :
    (ordinaryCross y τ w).natDegree = 44 ∧
    ∃ R, PencilSelection.Program PencilSelection.initial 7 R ∧ ordinaryCross y τ w ∈ R := by
  have hscale : y.scale (y.put w) (τ^3) = τ := by
    rw [Center.scale,y.right_inverse,hw,mul_div_cancel_right₀ _ (by norm_num),root3_cube]
  have hl : lead (y.put w) (τ^3) = 1 := by simp [lead,y.put_high w 44 (by decide)]
  have hshift : Physical45.shift (y.put w) (τ^3) = 0 := by simp [Physical45.shift,y.put_high w 43 (by decide)]
  have hn : y.normalize (y.put w) (τ^3) = ordinaryCross y τ w := by
    rw [Center.normalize,hl,hshift,mul_zero,taylor_zero,inv_one,one_smul]
    rfl
  have hroot : y.isRoot (y.put w) (τ^3) z := by
    rw [Center.isRoot,Center.ordinaryPair,hscale,hn]
    exact hz.trans (cross_active y ht w).symm
  exact y.root_exact (hscale.trans_ne ht) (hl.trans_ne one_ne_zero) hs hroot

#print axioms cross_active
#print axioms nil_split
#print axioms read_low
#print axioms independent_crossings
#print axioms program_at_cross
end
end MF25.Crossing44
