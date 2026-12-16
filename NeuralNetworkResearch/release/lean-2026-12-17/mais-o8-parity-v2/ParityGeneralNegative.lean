import ParityGeneralMirror
/-! # A negative-price balanced mask has strictly negative probe projection -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}


theorem negative_price_slope (hp : Epsilon ε) (hL : 8 ≤ L) {U : Hidden} {l : ℝ}
    (hs : widthShape L U l) (hb : U.2.1 < 0) (he : balanced L ε U)
    (hJ : (live L U).Nonempty) : maskField L ε (live L U) (probe L) < 0 := by
  classical
  have hl := lambda_neg_price hp hL hs hb he
  have hn := (present_signs hp he hJ).2
  let P := posMask L U
  let Z := P.filter fun i => p i = 0
  let R := P.filter fun i => p i ≠ 0
  let N := negMask L U
  let h := hR L
  let k := minWeight L ε / 2
  let H (i : Datum L) := 1+h*(p i:ℝ)
  have hk : 0 < k := by
    have hp' := hp.1
    have hl' : 0 < L := by omega
    unfold k minWeight
    positivity
  have hh : 0 < h := by unfold h; exact_mod_cast (show 0 < ceiling L by have := half_width hL;omega)
  have hgt (i : Datum L) (hi : i ∈ P) : (p i:ℝ)+l*c i < h := by
    have hg := mem_live.mp (mem_filter.mp hi).1
    rw [shape_gate hs] at hg
    by_contra! h
    exact hg.not_le (mul_nonpos_of_nonpos_of_nonneg hb.le (sub_nonneg.mpr h))
  have hplain (i : Datum L) (hi : i ∈ P) : weight ε i = minWeight L ε := by
    apply plain_weight
    intro hcl
    have hx := hgt i hi
    rw [hcl] at hx
    have hhc : h ≤ (L:ℝ) := by unfold h; exact_mod_cast (half_bounds L).1
    linarith only [hx,hhc,Nat.cast_nonneg (α:=ℝ) (p i),
      mul_lt_mul_of_pos_right hl (show 0 < (L:ℝ) by exact_mod_cast (show 0<L by omega))]
  have hm : maskField L ε (live L U) (probe L) =
      k*((∑ i ∈ P, H i) - ∑ i ∈ N, H i) := by
    unfold maskField
    have hm : ∑ i ∈ live L U, weight ε i/2 * label i * ip (x i) (probe L) =
        (∑ i ∈ P, weight ε i/2 * H i)-(∑ i ∈ N, weight ε i/2 * H i) := by
      unfold P N posMask negMask
      rw [sum_filter,sum_filter,←sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      dsimp [H,h,hR]
      rcases lt_or_gt_of_ne (encoded i).2.2.2.1 with h'|h' <;>
        simp [label,x,ip,h',h'.not_gt] <;> ring <;> simp
    rw [hm,mul_sub,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · exact sum_congr rfl fun i hi => by rw [hplain i hi]
    · exact sum_congr rfl fun i hi => by rw [negative_plain (mem_filter.mp hi).2]
  rw [hm]
  apply mul_neg_of_pos_of_neg hk
  apply sub_neg.mpr
  have hsz : ((Z.card:ℕ):ℝ) ≤ h-1 := by
    have hcf : Z.card ≤ (Icc 1 (ceiling L-1) : Finset ℕ).card := by
      apply card_le_card_of_injOn c
      · intro i hi
        have hx := hgt i (mem_filter.mp hi).1
        rw [(mem_filter.mp hi).2,Nat.cast_zero,zero_add] at hx
        have hc : (c i:ℝ) < h := by
          linarith only [hx,mul_lt_mul_of_pos_right hl (show 0 < (c i:ℝ) by exact_mod_cast (encoded i).2.1)]
        have hn' : c i < ceiling L := by unfold h at hc; exact_mod_cast hc
        exact Finset.mem_Icc.mpr ⟨(encoded i).2.1,by omega⟩
      · intro i hi j hj hc
        have hpi := (mem_filter.mp hi).2
        have hpj := (mem_filter.mp hj).2
        have hx := encoded i
        exact (encoding_bijective _ _ hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1).unique 
          ⟨rfl,rfl⟩ ⟨hpj.trans hpi.symm,hc.symm⟩
    rw [Nat.card_Icc] at hcf
    have hl' : 1 ≤ ceiling L := (by decide : 1 ≤ 4).trans (half_width hL)
    unfold h
    change (Z.card:ℝ) ≤ (ceiling L:ℝ)-1
    have he : Z.card+1 ≤ ceiling L := by omega
    have hh : (Z.card:ℝ)+1 ≤ (ceiling L:ℝ) := by exact_mod_cast he
    linarith only [hh]
  have heq : (∑ i ∈ Z, H i) = Z.card := by
    rw [show (∑ i ∈ Z, H i) = ∑ i ∈ Z, (1:ℝ) by
      exact sum_congr rfl fun i hi => by unfold H; rw [(mem_filter.mp hi).2]; norm_num]
    simp
  have hzr : (∑ i ∈ Z, H i)+(∑ i ∈ R, H i)=∑ i ∈ P, H i := by
    unfold Z R
    rw [sum_filter,sum_filter,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases hi : p i=0 <;> simp [hi]
  by_cases hr : R.Nonempty
  swap
  · obtain ⟨j,hj⟩ := hn
    have hjp : 2 ≤ (p j:ℝ) := by
      have hj' := (mem_filter.mp hj).2
      have := (encoded j).2.1
      exact_mod_cast (show 2 ≤ p j by omega)
    have hN := single_le_sum (f:=H) (fun i _ => by unfold H;positivity) hj
    rw [Finset.not_nonempty_iff_eq_empty.mp hr,sum_empty,heq,add_zero] at hzr
    unfold H at hN
    linarith only [hN,hsz,hzr,hh,mul_le_mul_of_nonneg_left hjp hh.le]
  have hs' (i : Datum L) (hi : i ∈ R) : ∃ j ∈ N, swapped 0 i j ∧ H i+h ≤ H j := by
    obtain ⟨hi,hp0⟩ := mem_filter.mp hi
    obtain ⟨hv,hi⟩ := mem_filter.mp hi
    have hx := encoded i
    obtain ⟨j,hj⟩ := swap_exists i (d:=0) (by simpa using hx.2.2.1)
      (by simpa using (Nat.pos_of_ne_zero hp0)) (by simpa using hx.1)
    have hpp : p j = c i := by simpa using hj.1
    have hcc : c j = p i := by simpa using hj.2
    have hjg : 0 < g U j := by
      have hu := mem_live.mp hv
      have he := swapped_gate (U:=U) hj
      have hw : U.2.2 < U.2.1 := by
        rw [hs.2]
        simpa only [one_mul] using mul_lt_mul_of_neg_right hl hb
      linarith only [he,hu,
        mul_nonneg (sub_nonneg.mpr (show (p i:ℝ) ≤ c i by exact_mod_cast hi.le)) (sub_nonneg.mpr hw.le)]
    refine ⟨j,mem_filter.mpr ⟨mem_live.mpr hjg,by rwa [hpp,hcc]⟩,hj,?_⟩
    unfold H
    rw [hpp]
    have hv : (p i:ℝ)+1 ≤ c i := by exact_mod_cast hi
    linarith only [mul_le_mul_of_nonneg_left hv hh.le]
  choose! f hfm hfs hfb using hs'
  have hj : Set.InjOn f (↑R : Set (Datum L)) := by
    intro i hi j hj h
    apply swap_inj (hfs i hi)
    rw [h]
    exact hfs j hj
  have hM : (∑ i ∈ R, (H i+h)) ≤ ∑ i ∈ N, H i := calc
    _ ≤ ∑ i ∈ R, H (f i) := sum_le_sum hfb
    _ = ∑ i ∈ R.image f, H i := (sum_image (f:=H) hj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (by rintro j hj; obtain ⟨i,hi,rfl⟩ := mem_image.mp hj;exact hfm i hi)
      (fun i _ _ => by unfold H;positivity)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hM
  rw [heq] at hzr
  have h1 : (1:ℝ) ≤ R.card := by exact_mod_cast Finset.one_le_card.mpr hr
  linarith only [hM,hzr,hsz,mul_le_mul_of_nonneg_right h1 hh.le]

#print axioms negative_price_slope


end MAIS.CoinLine.ParityGeneral
