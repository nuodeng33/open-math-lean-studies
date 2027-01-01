import JpPivot

noncomputable section

open Finset Classical
namespace Jump

variable {I : Type} {s : Finset I} {w : I → Atom} {p M : ℕ}

def code (M : ℕ) (a : Atom) : G := (M/a.n) • a.x

def fiber (s : Finset I) (w : I → Atom) (p M : ℕ) (y : G) : Finset I :=
  (fine s w p).filter fun i => code M (w i) = y

theorem fiber_mask (v : Pivot s w p M) (y t : G) :
    (∑ i ∈ fiber s w p M y, (w i).mask t) =
      if M • t = y then ∑ i ∈ fine s w p, (w i).mask t else 0 := by
  have h (i : I) (hi : i ∈ fine s w p) (ht : (w i).n • t = (w i).x) :
      code M (w i) = M • t := by
    unfold code
    rw [← ht,← mul_smul,Nat.div_mul_cancel (v.full i hi)]
  by_cases eq : M • t = y
  · simp only [eq,↓reduceIte]
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have hf : (w i).n • t ≠ (w i).x :=
      fun ht => hn (mem_filter.mpr ⟨hi,(h i hi ht).trans eq⟩)
    simp [Atom.mask,hf]
  · simp only [eq,↓reduceIte]
    apply sum_eq_zero
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hf : (w i).n • t ≠ (w i).x :=
      fun ht => eq ((h i hi ht).symm.trans he)
    simp [Atom.mask,hf]

theorem fine_shift (v : Pivot s w p M) (hw : Vanishes s w)
    {u : G} (hu : u ∈ K p) (t : G) :
    (∑ i ∈ fine s w p, (w i).mask t) =
    (∑ i ∈ fine s w p, (w i).mask (t-u)) := by
  have hs (r : G) : (∑ i ∈ s \ fine s w p, (w i).mask r) +
      (∑ i ∈ fine s w p, (w i).mask r) = 0 := by
    rw [sum_sdiff (show fine s w p ⊆ s from filter_subset _ _)]
    simpa using congrFun hw r
  have h : (∑ i ∈ s \ fine s w p, (w i).mask t) =
      (∑ i ∈ s \ fine s w p, (w i).mask (t-u)) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    have d : p ∣ (w i).n := not_not.mp (fun np => hn (mem_filter.mpr ⟨hi,np⟩))
    have q : (w i).n • u = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp
        ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((memK v.prime.pos).mp hu)).trans d)
    simp [Atom.mask,smul_sub,q]
  have x := hs (t-u)
  rw [← h] at x
  exact add_left_cancel ((hs t).trans x.symm)

end Jump
