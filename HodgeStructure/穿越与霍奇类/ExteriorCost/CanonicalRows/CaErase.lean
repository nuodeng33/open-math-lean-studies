import CaSwap

namespace CanonicalRows

variable {ι V A K : Type} [DecidableEq ι] [Ring A] [Field K] [Algebra K A]
variable (D : Data ι V A K)

def letters (s : Finset ι) (l : List V) : A := slots s (l.map D.odd)

def points (s : Finset ι) : A := ∑ i ∈ s, D.pt i

theorem letters_nil (s : Finset ι) : letters D s [] = 1 := slots_nil s

theorem letters_cons (s : Finset ι) (w : V) (l : List V) :
    letters D s (w::l) = ∑ i ∈ s, D.odd w i * letters D (s.erase i) l := rfl

theorem points_expand (s : Finset ι) (l : List V) :
    points D s * letters D s l =
      ∑ i ∈ s, D.pt i * letters D (s.erase i) l := by
  apply slots_point
  · intro a ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    exact fun i j => D.even i v j
  · intro a ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    exact fun i => D.top i v

theorem odd_drop (s : Finset ι) (w : V) (i : ι) :
    D.odd w i * points D (s.erase i) = points D s * D.odd w i := by
  unfold points
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_erase s (a:=i)
    (f:=fun j => D.odd w i*D.pt j) (by rw [← D.even,D.top])]
  exact Finset.sum_congr rfl fun j _ => (D.even j w i).symm

end CanonicalRows
