import RayMatricesLocal

/-! Recover the original ordering of the real roots from the three
unordered pairs in the table. This also transports the inverse columns. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
open MF25.Crossing44.Reconstructed MF25.RayJet Transition45 BoxCheck.Four
open scoped Matrix

theorem swap_secant421 (a b y z : K) (h : a ≠ b) :
    rev (b-a) * (z-y) = rev (a-b) * (y-z) ∧
    y - a * (rev (b-a) * (z-y)) = z - b * (rev (a-b) * (y-z)) := by
  have hab := sub_ne_zero.mpr h
  have hba := sub_ne_zero.mpr h.symm
  rw [rev_eq hab,rev_eq hba]
  constructor <;> field_simp <;> ring

theorem centerK_swap (k a b : K) (h : a ≠ b) : centerK k a b = centerK k b a := by
  have eq (i) := swap_secant421 a b (dualMark k a i).base (dualMark k b i).base h
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext (add_comm _ _) (mul_comm _ _))))
  · funext i
    simp only [centerK,slopeK,ite_eq_right h,ite_eq_right h.symm,(eq i).2]
  funext i
  simp only [centerK,slopeK,ite_eq_right h,ite_eq_right h.symm,(eq i).1]

theorem pair_slot_values {a b : K} (ha : a ∈ residues) (hb : b ∈ residues) (h : a ≠ b) :
    let j := pairSlot421 (posIndex a) (posIndex b)
    (firstAt j = a ∧ secondAt j = b) ∨ (firstAt j = b ∧ secondAt j = a) := by
  simp only [residues,Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    first | exact (h rfl).elim | decide +kernel

variable {z : Roots} {k : K} {u : Fin 3 → K}

theorem Reduced.local_center (h : Reduced z k u) (i : Site) :
    localCenter (scaleIndex k) (slotMap u i) = siteK k u i := by
  rw [localCenter,scale_index_eq h.kclass]
  rcases i with (j|j)|j
  · let a := MF25.FinitePair.left j
    let b := MF25.FinitePair.right j
    have hab : u a ≠ u b := h.distinct.ne (ne_of_lt (MF25.FinitePair.left_lt_right _))
    obtain he|he := pair_slot_values (h.vals a).1 (h.vals b).1 hab
    · exact congrArg₂ (centerK k) he.1 he.2
    exact (congrArg₂ (centerK k) he.1 he.2).trans (centerK_swap k _ _ hab.symm)
  · rfl
  have h0 : firstAt (mixedSlot421 (posIndex (u j))) = 0 := by
    generalize posIndex (u j) = l
    fin_cases l <;> rfl
  exact congrArg₂ (centerK k) h0 (second_index_eq (h.vals j).1)

theorem Reduced.local_kernel (h : Reduced z k u) (i : Site) :
    localKernel (scaleIndex k) (slotMap u i) = kernelK k u i := by
  rcases i with (j|j)|j
  · have lt (a b) : (pairSlot421 a b).val < 4 := by
      unfold pairSlot421
      split_ifs <;> decide
    have e : (slotMap u (.inl (.inl j))).val < 4 :=
      lt (posIndex (u (MF25.FinitePair.left j))) (posIndex (u (MF25.FinitePair.right j)))
    rw [localKernel,ite_eq_left e]
    rfl
  · rfl
  have no : ¬ (slotMap u (mixed j)).val < 4 := by
    change ¬ 4 + (posIndex (u j)).val < 4
    omega
  have e : secondAt (slotMap u (mixed j)) = u j := second_index_eq (h.vals j).1
  have c : localCenter (scaleIndex k) 3 = siteK k u contactSite := h.local_center contactSite
  change localKernel _ (slotMap u (mixed j)) = _
  rw [localKernel,ite_eq_right no,c,h.local_center,e]
  rfl

theorem Reduced.matches (h : Reduced z k u) (rows : ∀ i j, LocalRow i j) : Matches421 k u := by
  have e (i) := rows (scaleIndex k) (slotMap u i)
  have ge (j) : 4 ≤ (slotMap u (mixed j)).val := by
    change 4 ≤ 4 + (posIndex (u j)).val
    omega
  constructor
  · intro i
    apply Matrix.ext
    intro x y
    rw [(e i).model,h.local_center,h.local_kernel]
    rfl
  · intro i
    funext r
    rw [(e i).shape,h.local_center,h.local_kernel]
    rfl
  · intro j
    funext r
    rw [(e (mixed j)).cubic_model (ge j),h.local_center,h.local_kernel]
    rfl
  intro j
  rw [(e (mixed j)).cubic_shape (ge j),h.local_center,h.local_kernel]
  rfl

#print axioms centerK_swap
#print axioms Reduced.local_center
#print axioms Reduced.local_kernel
#print axioms Reduced.matches
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
