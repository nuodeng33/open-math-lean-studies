import OddPassBasics

namespace KSOdd

variable {R ι : Type*} [CommRing R]

theorem koszul {x : ι → R} {J : Ideal R} (hr : RegularModulo x J)
    (s : Finset ι) (u : ι → R) (hu : ∑ i ∈ s, u i * x i ∈ J) :
    ∃ m : ι → ι → R, Skew m ∧
      ∀ i ∈ s, u i - (∑ j ∈ s, m i j * x j) ∈ J := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty =>
    exact ⟨fun _ _ => 0, ⟨fun _ => rfl,by simp⟩,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hu
    obtain ⟨w,hw⟩ := hr s i hi (u i)
      ⟨fun j => -u j, by simpa [neg_mul] using hu⟩
    let v := fun j => u j + w j * x i
    have hs : ∑ j ∈ s, v j * x j ∈ J := by
      have aux := J.sub_mem hu (J.mul_mem_right (x i) hw)
      have he : (∑ j ∈ s, v j * x j) =
          u i*x i + (∑ j ∈ s, u j*x j) - (u i - ∑ j ∈ s, w j*x j) * x i := by
        simp only [v,add_mul,Finset.sum_add_distrib,
          show ∀ j, w j*x i*x j = w j*x j*x i from fun _ => by ring,
          ← Finset.sum_mul]
        ring
      exact he.symm ▸ aux
    obtain ⟨m,hm,hrow⟩ := ih v hs
    let H := fun p q => if p=i then (if q=i then 0 else w q)
                        else if q=i then -w p else m p q
    refine ⟨H, ?_, ?_⟩
    · constructor
      · intro p
        by_cases h : p=i <;> simp [H,h,hm.1]
      · intro p q
        by_cases hp : p=i <;> by_cases hq : q=i
          <;> simp [H,hp,hq]
        exact hm.2 p q
    intro p hp
    rw [Finset.sum_insert hi]
    rcases Finset.mem_insert.mp hp with hp'|h
    · subst i
      have hsum : (∑ j ∈ s, H p j * x j) = ∑ j ∈ s, w j * x j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ p := by intro h; subst j; exact hi hj
        simp [H,hne]
      rw [hsum]
      simpa [H] using hw
    · have hne : p ≠ i := by intro h'; subst p; exact hi h
      have hsum : (∑ j ∈ s, H p j * x j) = ∑ j ∈ s, m p j * x j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := by intro h'; subst j; exact hi hj
        simp [H,hne,hji]
      rw [hsum,show H p i = -w p by simp [H,hne],
        show ∀ z, u p - (-w p*x i+z) = v p-z from fun _ => by unfold v; ring]
      exact hrow p h

end KSOdd
