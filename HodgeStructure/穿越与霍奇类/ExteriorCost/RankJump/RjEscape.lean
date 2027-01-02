import RjWord

noncomputable section
namespace RankJump

variable {ι : Type} [LinearOrder ι] [Fintype ι]

def outskirts (r : ℕ) (x : Word ι) : Prop :=
  ∃ i, ∀ j, j ≠ i → ofLex x j < 2*r

omit [LinearOrder ι] [Fintype ι] in
theorem large_pair [Nonempty ι] {r : ℕ} {x : Word ι} (h : ¬outskirts r x) :
    ∃ i j, i ≠ j ∧ 2*r ≤ ofLex x i ∧ 2*r ≤ ofLex x j := by
  unfold outskirts at h
  push Not at h
  obtain ⟨i,_,hi⟩ := h (Classical.arbitrary ι)
  obtain ⟨j,nj,hj⟩ := h i
  exact ⟨i,j,nj.symm,hi,hj⟩

def turn (i j : ι) (r a : ℕ) : Word ι :=
  ray i a + ray j (2*r-a)

theorem turn_wt (i j : ι) (r : ℕ) (a : Fin (2*r+1)) : wt (turn i j r a) = 2*r := by
  rw [turn,add_wt,ray_wt,ray_wt]
  omega

omit [Fintype ι] in
theorem turn_inj {i j : ι} (n : i ≠ j) (r : ℕ) :
    Function.Injective (fun a : Fin (2*r+1) => turn i j r a) := by
  intro a b e
  apply Fin.ext
  have t := congrArg (fun w : Word ι => ofLex w i) e
  change ofLex (turn _ _ _ a) i = ofLex (turn _ _ _ b) i at t
  rw [turn,turn,put,put] at t
  simpa [ray,n] using t

omit [Fintype ι] in
theorem twin (i j : ι) (r : ℕ) (a : Fin (2*r+1)) :
    turn i j r a + turn j i r a = ray i (2*r) + ray j (2*r) := by
  have e : a.val + (2*r-a.val) = 2*r := by omega
  unfold turn
  rw [add_comm (ray j a.val),add_add_add_comm,ray_add,ray_add,e,add_comm _ a.val,e]

theorem keep {α β : Type} [DecidableEq β] [Fintype α] (l : α → β)
    (hl : Function.Injective l) (f : Finset β) :
    (Finset.univ.filter (fun i => l i ∈ f)).card ≤ f.card := by
  rw [← Finset.card_image_of_injective _ hl]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  exact (Finset.mem_filter.mp hi).2

theorem avoid {α β : Type} [DecidableEq β] [Fintype α] (l r : α → β)
    (hl : Function.Injective l) (hr : Function.Injective r) (f g : Finset β)
    (h : f.card + g.card < Fintype.card α) :
    ∃ i, l i ∉ f ∧ r i ∉ g := by
  classical
  by_contra! b
  have t : (Finset.univ : Finset α) ⊆
      (Finset.univ.filter (fun i => l i ∈ f)) ∪ (Finset.univ.filter (fun i => r i ∈ g)) := by
    intro i _
    by_cases a : l i ∈ f
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b i a⟩)
  have e := (Finset.card_le_card t).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (keep l hl f) (keep r hr g)))
  rw [Finset.card_univ] at e
  exact (not_le_of_gt h) e

end RankJump
