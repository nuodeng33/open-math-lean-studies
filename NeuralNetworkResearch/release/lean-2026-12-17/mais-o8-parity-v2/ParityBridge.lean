import ParityFarey
namespace MAIS.CoinLine.Parity.DownCheck
open Mixed Finset

def test (s : Fr) (side : Bool) (j d : ℕ) : ℕ :=
  if j < d then (if side then H s j d else 0) else (if side then 0 else H s (j+1) d)

def site (s : Fr) (side : Bool) (i : Site) : ℕ :=
  if (decide (p i < c i)) = side then H s (p i) (c i) else 0

theorem site_eq (s : Fr) (side : Bool) (i : Site) :
    site s side i = test s side i.2.val (c i) := by
  unfold site test p
  by_cases hp : i.2.val < c i
  · cases side <;> simp [hp]
  · have h : ¬i.2.val+1 < c i := by omega
    cases side <;> simp [hp,h]

theorem row_test (s : Fr) (side : Bool) (d : ℕ) (hd : d ≤ 827) (hs : 0 < s.2) :
    row s side d = 2 * ∑ j ∈ range 827, test s side j d := by
  rw [row_eq _ _ _ hs]
  apply congrArg (fun n : ℕ => 2*n)
  cases side
  · let f := fun j => test s false j d
    have e : ∑ j ∈ range 827, f j = ∑ j ∈ range (d+827), f j := by
      refine sum_subset (range_mono (by omega)) ?_
      intro i _ hi
      have h : 827 ≤ i := le_of_not_gt (mt mem_range.mpr hi)
      have ht : 414*s.2 ≤ s.2*(i+1) := by
        rw [Nat.mul_comm 414]
        exact Nat.mul_le_mul_left _ (by omega)
      simp only [f,test,if_neg (by omega : ¬ i < d),Bool.false_eq_true,if_false,H]
      omega
    have h0 : ∑ i ∈ range d, f i = 0 := by
      apply sum_eq_zero
      intro i hi
      simp [f,test,mem_range.mp hi]
    change (∑ j ∈ range 827, H s (d+1+j) d) = ∑ j ∈ range 827, f j
    rw [e,sum_range_add,h0,zero_add]
    apply sum_congr rfl
    intro j _
    simp [f,test,Nat.not_lt.mpr (Nat.le_add_right d j),show d+1+j=d+j+1 by omega]
  · have e : (∑ i ∈ range d, test s true i d) = ∑ i ∈ range 827, test s true i d := by
      refine sum_subset (range_mono hd) ?_
      intro i _ hi
      simp [test,mt mem_range.mpr hi]
    rw [← e]
    apply sum_congr rfl
    intro i hi
    change i ∈ range d at hi
    simp [test,mem_range.mp hi]

theorem grid_total {s : Fr} (side : Bool) (hs : 0 < s.2) (hg : s.2 < s.1) :
    total s side 414 = 2 * ∑ i : Site, site s side i := by
  let f := fun j : ℕ => row s side (j+1)
  have cut : ∑ j ∈ range 414, f j = ∑ j ∈ range L, f j := by
    refine sum_subset (range_mono (by decide : 414 ≤ L)) ?_
    intro j hj hn
    have hc : 414 ≤ j := le_of_not_gt (mt mem_range.mpr hn)
    have h : 414*s.2 ≤ s.1*(j+1) := by
      rw [Nat.mul_comm 414]
      exact Nat.mul_le_mul hg.le (by omega)
    unfold f
    rw [row_eq _ _ _ hs]
    simp only [H,Nat.sub_eq_zero_of_le h,Nat.zero_sub,sum_const_zero,mul_zero]
  rw [total_eq,cut,← sum_range_reflect f L]
  rw [← Fin.sum_univ_eq_sum_range _ L,Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have hd : L-1-i.val+1=L-i.val := by have := i.isLt; omega
  unfold f
  rw [hd,row_test s side (L-i.val) (Nat.sub_le L i.val) hs]
  simp only [site_eq,c]
  exact congrArg (fun n : ℕ => 2*n)
    (Fin.sum_univ_eq_sum_range (fun k => test s side k (L-i.val)) L).symm

end MAIS.CoinLine.Parity.DownCheck
