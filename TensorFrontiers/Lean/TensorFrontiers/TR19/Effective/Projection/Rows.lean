module

public import TensorFrontiers.TR19.Effective.Projection.Coefficients

/-! Bounds on the number of rows and the expression size of every coefficient. -/

@[expose] public section
set_option autoImplicit false

open TensorFrontiers.Exact StructureCompetition.RealProjection Polynomial
open scoped Polynomial

namespace TensorFrontiers.TR19.Effective.Projection

def headsBound (b : ℕ) : ℕ := b * (b + 1)

def padBound (b : ℕ) : ℕ := max (headsBound b + 1) (b + b)

def reducedBound (b : ℕ) : ℕ := max (b + headsBound b + 1) (b + 2 * b)

def nextBound (b : ℕ) : ℕ := padBound (reducedBound b)

variable {ι : Type} {b : ℕ} {S : Finset (ZPoly ι)[X]} {p : (ZPoly ι)[X]}

private theorem cuts_card (hp : Lifted b p) : (cuts p).card ≤ b + 1 := by
  let _ : DecidableEq (ZPoly ι) := Classical.typeDecidableEq _
  unfold cuts
  exact Finset.card_image_le.trans (by rw [Finset.card_range]; exact Nat.succ_le_succ hp.1)

private theorem jets_card (hp : Lifted b p) : (jets p).card ≤ b + 1 := by
  let _ : DecidableEq (ZPoly ι) := Classical.typeDecidableEq _
  unfold jets
  exact Finset.card_image_le.trans (by rw [Finset.card_range]; exact Nat.succ_le_succ hp.1)

private theorem union_card {α : Type} [DecidableEq α] {f : (ZPoly ι)[X] → Finset α}
    (h : Rows b S) (hf : ∀ p, Lifted b p → (f p).card ≤ b + 1) :
    (S.biUnion f).card ≤ headsBound b :=
  (Finset.card_biUnion_le_card_mul S f _ (fun p hp => hf p (h.2 p hp))).trans
    (Nat.mul_le_mul_right _ h.1)

theorem heads_family (h : Rows b S) : Family (headsBound b) (heads S) := by
  let _ : DecidableEq (ZPoly ι) := Classical.typeDecidableEq _
  constructor
  · unfold heads
    apply union_card h
    exact fun _ hp => Finset.card_image_le.trans (cuts_card hp)
  intro z hz
  unfold heads at hz
  obtain ⟨p,hp,hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
  exact ((cut_row (h.2 p hp) hq).2 q.natDegree).mono (Nat.le_mul_of_pos_right b (Nat.succ_pos b))

theorem pad_rows (h : Rows b S) : Rows (padBound b) (pad S) := by
  let _ : DecidableEq (ZPoly ι) := Classical.typeDecidableEq _
  constructor
  · unfold pad
    apply (Finset.card_insert_le _ _).trans
    apply le_trans _ (le_max_left _ _)
    exact Nat.succ_le_succ (union_card h (fun _ hp => jets_card hp))
  intro q hq
  unfold pad at hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact zero_row
  obtain ⟨p,hp,hq⟩ := Finset.mem_biUnion.mp hq
  exact (jet_row (h.2 p hp) hq).mono (le_max_right _ _)

theorem reduced_rows (h : Rows b S) (hp : Lifted b p) :
    Rows (reducedBound b) (reduced p S) := by
  let _ : DecidableEq (ZPoly ι) := Classical.typeDecidableEq _
  constructor
  · unfold reduced
    apply (Finset.card_insert_le _ _).trans
    apply le_trans _ (le_max_left _ _)
    apply Nat.succ_le_succ
    apply (Finset.card_union_le _ _).trans
    refine Nat.add_le_add h.1 (union_card h ?_)
    exact fun _ hq => Finset.card_image_le.trans (cuts_card hq)
  have hb : b ≤ reducedBound b := (Nat.le_add_right b (2 * b)).trans (le_max_right _ _)
  intro q hq
  unfold reduced at hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact (shorten_row hp).mono hb
  rcases Finset.mem_union.mp hq with hq | hq
  · exact (h.2 q hq).mono hb
  obtain ⟨r,hr,hq⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hq
  exact (residue_row hp (cut_row (h.2 r hr) hu)).mono (le_max_right _ _)

theorem next_rows (h : Rows b S) (hp : p ∈ S) :
    Rows (nextBound b) (Exact.next S p) := by
  let _ : DecidableEq (ZPoly ι) := Classical.typeDecidableEq _
  unfold Exact.next nextBound
  refine pad_rows (reduced_rows ?_ (h.2 p hp))
  exact ⟨Finset.card_erase_le.trans h.1, fun q hq => h.2 q (Finset.mem_erase.mp hq).2⟩

end TensorFrontiers.TR19.Effective.Projection
