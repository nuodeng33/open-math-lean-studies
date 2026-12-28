import OrbitZeroThin

/-! Parameter counts including input scale and translation. -/

namespace MF25.OrbitZero
open Polynomial StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section

set_option maxHeartbeats 1000000

def packHigh (r : ℕ) (left : Bool) (i : ℕ) : Param r :=
  if i < 3 then knob r (i+2)
  else if i=3 then (if left then knob r 5 else 0)
  else if i=4 then (if left then -2*knob r 6 else knob r 5)
  else if i=5 then 0
  else if i=6 then knob r 6
  else if i=7 then (if left then 0 else knob r 7-knob r 8+knob r 9)
  else knob r (i-1)

def unpackHigh (r : ℕ) (left : Bool) (p : ℝ[X]) (a b : ℝ) (j : Fin r) : ℝ :=
  if j.val=0 then a else if j.val=1 then b
  else if j.val≤4 then p.coeff (j.val-2)
  else if j.val=5 then (if left then p.coeff 3 else p.coeff 4)
  else if j.val=6 then p.coeff 6
  else p.coeff (j.val+1)

variable {r : ℕ}

theorem high_thin (hr : 8 ≤ r) (left : Bool) :
    smallImage (image (if left then A else B) r) := by
  apply small_code (knob r 0) (knob r 1) (packHigh r left)
  rintro _ ⟨p,hp,d,_,a,b,_,rfl⟩
  let w := unpackHigh r left p a b
  have read₀ (j : ℕ) (hj : j < 7) :
      MvPolynomial.eval w (knob r j) =
        if j=0 then a else if j=1 then b else if j≤4 then p.coeff (j-2)
        else if j=5 then (if left then p.coeff 3 else p.coeff 4)
        else p.coeff 6 := by
    rw [read_knob _ _ (by omega)]
    unfold w unpackHigh
    simp only
    split_ifs <;> first | rfl | omega
  have read₁ (j : ℕ) (hj : 7 ≤ j) :
      MvPolynomial.eval w (knob r j) = p.coeff (j+1) := by
    by_cases h : j < r
    · rw [read_knob _ _ h]
      unfold w unpackHigh
      simp only
      split_ifs <;> first | rfl | omega
    rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j+1 by omega)]
    simp [knob,h]
  refine ⟨p,w,d.le,?_,?_⟩
  · intro i _
    by_cases hi : 8 ≤ i
    · have e : packHigh r left i = knob r (i-1) := by
        unfold packHigh
        split_ifs <;> first | rfl | omega
      rw [e,read₁ _ (by omega),Nat.sub_add_cancel (by omega)]
    have low : i ≤ 7 := by omega
    cases left
    · change B p at hp
      obtain ⟨_,h3,h5,h7⟩ := hp
      interval_cases i <;> norm_num [packHigh,h3,h5,h7,read₀ 2 (by decide),
        read₀ 3 (by decide),read₀ 4 (by decide),read₀ 5 (by decide),
        read₀ 6 (by decide),read₁ 7 (by decide),read₁ 8 (by decide),read₁ 9 (by decide)]
    change A p at hp
    obtain ⟨_,h4,h5,h7⟩ := hp
    interval_cases i <;> norm_num [packHigh,h4,h5,h7,read₀ 2 (by decide),
      read₀ 3 (by decide),read₀ 4 (by decide),read₀ 5 (by decide),read₀ 6 (by decide)]
  simp [read₀ 0 (by decide),read₀ 1 (by decide),move]

theorem both_thin (hr : 8 ≤ r) : smallImage (image (fun p => A p ∨ B p) r) := by
  have ha : smallImage (image A r) := high_thin hr true
  have hb : smallImage (image B r) := high_thin hr false
  apply (ha.union hb).mono
  rintro _ ⟨p,h,d,nz,a,b,u,rfl⟩
  rcases h with h|h
  · exact Or.inl ⟨p,h,d,nz,a,b,u,rfl⟩
  exact Or.inr ⟨p,h,d,nz,a,b,u,rfl⟩

theorem B_six_thin : smallImage (image B 6) :=
  two_gaps (u:=3) (v:=5) (by decide) (by decide) fun _ hp _ => ⟨hp.2.1,hp.2.2.1⟩

theorem single_thin (hr : 9 ≤ r) : smallImage (image S r) :=
  two_gaps (u:=6) (v:=9) (by decide) hr fun _ hp _ => ⟨hp.2.1,hp.2.2.1⟩

#print axioms both_thin
#print axioms B_six_thin
#print axioms single_thin

end
end MF25.OrbitZero
