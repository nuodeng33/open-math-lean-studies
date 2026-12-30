import ShoalPivot

namespace LocalArity
open Finset
noncomputable section
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {M J : Ideal R}

def read (z t : ι → R) := ∑ i, t i * z i

theorem read_single (z : ι → R) (i : ι) (c : R) : read z (Pi.single i c) = c * z i := by
  simp [read,Pi.single_apply,ite_mul]

omit [DecidableEq ι] in
theorem read_sub (z t u : ι → R) : read z (t-u) = read z t - read z u := by
  simp [read,sub_mul,sum_sub_distrib]

omit [DecidableEq ι] in
theorem read_mul (z t : ι → R) (a : R) : read z (a • t) = a * read z t := by
  simp [read,mul_sum,mul_assoc]

def lifted (i : ι) (a b v : ι → R) := (fun j => a j * v j) - Pi.single i (read b v)

theorem read_lifted (i : ι) (a b v z : ι → R) :
    read z (lifted i a b v) = read (fun j => a j*z j-b j*z i) v := by
  rw [lifted,read_sub,read_single]
  unfold read
  rw [sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem one_more (hM : M.IsMaximal) (h : branch M J) {S : Finset ι} (hs : S.Nonempty)
    (z : ι → R) (Q : R → Prop)
    (ih : ∀ i ∈ S, ∀ y : ι → R, ∃ v : ι → R, fits (S.erase i) v ∧
      (∃ j ∈ S.erase i, v j ∉ M) ∧ Q (read y v)) :
    ∃ u : ι → R, fits S u ∧ (∃ j ∈ S, u j ∉ M) ∧
      read z u ∈ J ∧ Q (read z u) := by
  obtain ⟨i,hi,a,b,ha,hb⟩ := eliminate hM h z S hs
  let y : ι → R := fun j => a j*z j-b j*z i
  obtain ⟨v,hv,⟨j,hj,hn⟩,hq⟩ := ih i hi y
  refine ⟨lifted i a b v,?_,⟨j,mem_of_mem_erase hj,?_⟩,?_,?_⟩
  · intro k hk
    have hki : k ≠ i := by rintro rfl; exact hk hi
    have hz := hv k (fun e => hk (mem_of_mem_erase e))
    simp [lifted,hki,hz]
  · simp only [lifted,Pi.sub_apply,Pi.single_apply,ite_eq_right (mem_erase.mp hj).1,sub_zero]
    exact hM.isPrime.mul_notMem (ha j) hn
  · rw [read_lifted,read]
    apply J.sum_mem
    intro k _
    by_cases hk : k ∈ S
    · exact J.mul_mem_left (v k) (hb _ hk)
    · rw [hv k (fun e => hk (mem_of_mem_erase e)),zero_mul]
      exact J.zero_mem
  · rw [read_lifted]
    exact hq

end
end LocalArity
