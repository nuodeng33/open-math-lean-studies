import ParityHeaderCore
import ParityOppositeNeutralHeader
/-! A single, signed integer envelope for two mathematically distinct
resonances. The negative grid lower bound is the same physical bound
as in ParityOppositeNeutralBudget; here the target sign is unrestricted. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail.Neutral
set_option maxRecDepth 4096

open Finset Mixed MAIS.CoinLine.Parity.Original
attribute [local irreducible] live stratum

theorem off_top_arithmetic {M : Finset Site} {t : Site} (ht : t∉M) (hT : c t≠L)
    (h : normal (insert t M) t=0 ∨ size (gradient0 M)=size (gradient0 (insert t M)))
    (s : Bool) (n : ℕ)
    (hTop : top2 s (p t) (c t) n=2*(∑ i ∈ M.filter (fun i => c i=L),cellZ t i)) :
    (308947:ℤ)∣top2 s (p t) (c t) n ∧ budget s (p t) (c t) n ∧
    |762364076*top2 s (p t) (c t) n+308947*(2*(∑ i ∈ M.filter (fun i => c i≠L),cellZ t i))| ≤
      2*308947*shape (p t) (c t) := by
  let M' := M.filter (fun i => c i≠L)
  let Top := M.filter (fun i => c i=L)
  have nonneg (i : Site) : 0≤dotZ t i := by unfold dotZ; positivity
  have hC (i : Site) : -negativeMoment t i≤cellZ t i := by
    have he := (encoded i).2.2.2.1
    have hne : c i≠p i := Ne.symm he
    rcases lt_or_gt_of_ne hne with h|h
    · simp only [negativeMoment,if_pos h,cellZ,labelZ,if_neg h.not_gt,neg_one_mul]
      exact le_rfl
    · simp only [negativeMoment,if_neg h.not_gt,cellZ,labelZ,if_pos h,one_mul,neg_zero]
      exact nonneg i
  have hB : -(∑ i : Site,negativeMoment t i)≤∑ i ∈ M',cellZ t i := by
    calc
      -(∑ i : Site,negativeMoment t i) ≤ -(∑ i ∈ M',negativeMoment t i) := by
        apply neg_le_neg
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro i _ _
        unfold negativeMoment
        split
        · exact nonneg i
        · exact le_rfl
      _ = ∑ i ∈ M',-negativeMoment t i := by rw [sum_neg_distrib]
      _ ≤ _ := sum_le_sum fun i _ => hC i

  have hsplit : (∑ i ∈ Top,cellZ t i)+(∑ i ∈ M',cellZ t i)=∑ i ∈ M,cellZ t i :=
    sum_filter_add_sum_filter_not M (fun i => c i=L) (cellZ t)
  let T := top2 s (p t) (c t) n
  let F := 2*(∑ i ∈ M',cellZ t i)
  have hS : 0≤shape (p t) (c t) := nonneg t
  have hh : |cellZ t t|=shape (p t) (c t) := by
    rw [cellZ,abs_mul,abs_of_nonneg (nonneg t)]
    unfold labelZ
    split <;> simp only [abs_one,abs_neg,one_mul] <;> rfl
  have hJ : 762364076*T+308947*F = -308947*cellZ t t ∨
      762364076*T+308947*F = -617894*cellZ t t := by
    change T=2*(∑ i ∈ Top,cellZ t i) at hTop
    rcases h with hz|hd
    · right
      rw [normal_int_expansion] at hz
      have h0 := (mul_eq_zero.mp hz).resolve_left normalScale_pos.ne'
      have h1 : 308947*(∑ i ∈ insert t M,cellZ t i)+
          762055129*(∑ i ∈ (insert t M).filter (fun i => c i=L),cellZ t i)=0 := by
        exact_mod_cast h0
      rw [sum_insert ht,filter_insert,if_neg hT,←hsplit] at h1
      change 308947*(cellZ t t+((∑ i ∈ Top,cellZ t i)+(∑ i ∈ M',cellZ t i)))+
          762055129*(∑ i ∈ Top,cellZ t i)=0 at h1
      rw [hTop];unfold F
      linear_combination 2*h1
    · left
      have h0 := equal_size_integer_identity ht hd
      rw [if_neg hT,add_zero,←hsplit] at h0
      change 308947*(2*((∑ i ∈ Top,cellZ t i)+(∑ i ∈ M',cellZ t i))+cellZ t t)+
          762055129*(2*(∑ i ∈ Top,cellZ t i))=0 at h0
      rw [hTop];unfold F
      linear_combination h0
  have hd : (308947:ℤ) ∣ T := by
    have hb : (67627:ℤ)*762364076-166877799*308947=-1 := by norm_num
    rcases hJ with h1|h2
    · refine ⟨67627*(F+cellZ t t)+166877799*T,?_⟩
      linear_combination -67627*h1+T*hb
    · refine ⟨67627*(F+2*cellZ t t)+166877799*T,?_⟩
      linear_combination -67627*h2+T*hb
  have hL : |762364076*T+308947*F| ≤ 2*308947*shape (p t) (c t) := by
    rcases hJ with h1|h2
    · rw [h1,abs_mul,hh]; norm_num; linarith
    · rw [h2,abs_mul,hh]; norm_num
  refine ⟨hd,?_,hL⟩
  have hGrid := negative_weighted_grid t
  change 762364076*T - 308947*(683102+377072304*(p t:ℤ)+188536152*(c t:ℤ))≤
    2*308947*shape (p t) (c t)
  have hUpper := (abs_le.mp hL).2
  unfold F at hUpper
  linarith only [hUpper,hGrid,hB]

#print axioms off_top_arithmetic

end MAIS.CoinLine.Parity.SingleTail.Neutral
