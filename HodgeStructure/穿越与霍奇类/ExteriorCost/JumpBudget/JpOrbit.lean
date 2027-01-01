import JpFiber

noncomputable section

open Finset Classical
namespace Jump

variable {I : Type} {s : Finset I} {w : I → Atom} {p M d : ℕ} {u y : G}

def row (s : Finset I) (w : I → Atom) (p M : ℕ) (y u : G) : Finset I :=
  fiber s w p M (y + M • u)

theorem row_mask (v : Pivot s w p M) (hw : Vanishes s w)
    (y : G) (hu : u ∈ K p) :
    (∑ i ∈ row s w p M y u, (w i).mask) =
    (∑ i ∈ row s w p M y 0, ((w i).shift u).mask) := by
  ext t
  simp only [Finset.sum_apply,Atom.shift_mask,row,smul_zero,add_zero,fiber_mask v]
  by_cases eq : M • t = y + M • u
  · simp [smul_sub,eq,fine_shift v hw hu t]
  · simp [smul_sub,sub_eq_iff_eq_add,eq]

theorem row_in_fine {i : I} (hi : i ∈ row s w p M y u) : i ∈ fine s w p :=
  (mem_filter.mp hi).1

theorem row_sub (s : Finset I) (w : I → Atom) (p M : ℕ) (y u : G) :
    row s w p M y u ⊆ s := fun _ hi => (mem_filter.mp (row_in_fine hi)).1

theorem row_proper (v : Pivot s w p M) (y u : G) :
    (row s w p M y u).card < s.card := by
  obtain ⟨i,hi,dv⟩ := v.large
  exact card_lt_card ⟨row_sub _ _ _ _ _ _,fun h =>
    (mem_filter.mp (row_in_fine (h hi))).2 dv⟩

theorem row_nonempty (v : Pivot s w p M) (hw : Vanishes s w)
    (pr : Primitive s w) (hy : (row s w p M y 0).Nonempty) (hu : u ∈ K p) :
    (row s w p M y u).Nonempty := by
  by_contra he
  have h := row_mask v hw y hu
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at h
  apply pr _ (row_sub _ _ _ _ _ _) (card_pos.mpr hy) (row_proper v y 0)
  ext t
  have hh := congrFun h (t+u)
  simpa [Atom.shift_mask] using hh.symm

theorem row_optimum (v : Pivot s w p M) (hw : Vanishes s w)
    (pr : Primitive s w) :
    ∃ y, 1 ≤ (row s w p M y 0).card ∧ ∀ u ∈ K p,
       (row s w p M y 0).card ≤ (row s w p M y u).card := by
  obtain ⟨i,hi,least⟩ := exists_min_image (fine s w p)
    (fun i => (fiber s w p M (code M (w i))).card) v.small
  let y := code M (w i)
  have hy : (row s w p M y 0).Nonempty :=
    ⟨i,mem_filter.mpr ⟨hi,by simp [y]⟩⟩
  refine ⟨y,card_pos.mpr hy,?_⟩
  intro u hu
  obtain ⟨j,hj⟩ := row_nonempty v hw pr hy hu
  obtain ⟨fin,eq⟩ := mem_filter.mp hj
  simpa only [row,smul_zero,add_zero,y,eq] using least j fin

end Jump
