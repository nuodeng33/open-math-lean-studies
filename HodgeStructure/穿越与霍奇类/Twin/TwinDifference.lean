import TwinOrbit

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I]

def sheetFlip (i : I) : Equiv.Perm (I → Bool) where
  toFun z u := if u=i then !(z u) else z u
  invFun z u := if u=i then !(z u) else z u
  left_inv z := by funext x; by_cases h : x=i <;> simp [h]
  right_inv z := by funext x; by_cases h : x=i <;> simp [h]

def orientationBit (z : I → Bool) : ℤˣ := ∏ i, sheet (z i)

theorem flip_one (i : I) (z : I → Bool) :
    orientationBit (sheetFlip i z) = -orientationBit z := by
  have hm : (fun j => sheet (sheetFlip i z j)) = singleTag i (-1) (fun j => sheet (z j)) := by
    funext j
    by_cases hj : j=i
    · subst j
      cases hz : z i <;> simp [sheetFlip,hz,singleTag,sheet]
    simp [sheetFlip,hj,singleTag]
  unfold orientationBit
  rw [show (∏ u, sheet (sheetFlip i z u)) =
       (∏ u, singleTag i (-1) (fun j => sheet (z j)) u) from
       congrArg (fun g : I → ℤˣ => ∏ u, g u) hm,single_product,neg_one_mul]

omit [Fintype I] in
theorem flip_hidden {S : Finset I} {i : I} (hi : i ∉ S) (z : I → Bool) :
    ∀ k ∈ S, sheetFlip i z k = z k := by
  intro k hk
  have hn : k ≠ i := by rintro rfl; exact hi hk
  simp [sheetFlip,hn]

def contrast {K : Type*} [CommRing K] (f : (I → Bool) → K) :=
  ∑ z, (↑(orientationBit z : ℤ) : K) * f z

theorem hidden_zero {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {f : (I → Bool) → K} {i : I} (h : ∀ z, f (sheetFlip i z) = f z) :
    contrast f = 0 := by
  have hn : contrast f = -contrast f := by
    unfold contrast
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv (sheetFlip i)
    intro z
    rw [h,flip_one]
    simp
  have he : (2 : K) * contrast f = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hn
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem faces_zero {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {D : Type*} [Fintype D] (f : D → (I → Bool) → K)
    (h : ∀ d, ∃ i, ∀ z, f d (sheetFlip i z) = f d z) :
    contrast (fun z => ∑ d, f d z) = 0 := by
  unfold contrast
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun d _ => ?_
  obtain ⟨_,hi⟩ := h d
  exact hidden_zero hi

end
end RulingTrace
