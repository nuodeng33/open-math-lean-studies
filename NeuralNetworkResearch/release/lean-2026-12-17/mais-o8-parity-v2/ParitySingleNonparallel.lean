import ParitySingleZeroStructure

/-! The original strict-top arithmetic supplies actual noncollinearity:
a gradient parallel to the tied feature would force two impossible top
projection divisibilities. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Finset Mixed
open MAIS.CoinLine.Parity.Original
attribute [local irreducible] live stratum
set_option maxRecDepth 4096

theorem top_projection_mod (M : Finset Site) (f : Site → ℤ)
    (h : ∑ i ∈ M, weight eps i/2*label i*(f i:ℝ) = 0) :
    (1361:ℤ) ∣ ∑ i ∈ M.filter (fun i => c i=L), labelZ i * f i := by
  let G (i : Site) : ℤ := (308947+(if c i=L then 762055129 else 0))* (labelZ i*f i)
  let e := eps/(827:ℝ)^2/308947/2
  have he : 0 < e := by unfold e eps; norm_num
  have hx : (∑ i ∈ M, weight eps i/2*label i*(f i:ℝ)) = e * (↑(∑ i ∈ M,G i):ℝ) := by
    rw [Int.cast_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [base_weight,←label_eq]
    unfold G e
    push_cast
    split <;> ring
  rw [hx] at h
  have h0 := (mul_eq_zero.mp h).resolve_left he.ne'
  have hz : (∑ i ∈ M, G i) = 0 := by exact_mod_cast h0
  apply weighted_top_mod (∑ i ∈ M, labelZ i * f i)
  rw [sum_filter,mul_sum,mul_sum,←sum_add_distrib]
  refine Eq.trans ?_ hz
  apply sum_congr rfl
  intro i _
  unfold G
  split <;> ring

private theorem top_label {i : Site} (hi : c i=L) : labelZ i=1 := by
  have h := (encoded i).1
  have hn := (encoded i).2.2.2.1
  rw [labelZ,if_pos (by omega)]

private theorem top_card_bound (M : Finset Site) :
    (M.filter (fun i => c i=L)).card ≤ 827 := by
  suffices (M.filter (fun i => c i=L)).card ≤ (range 827).card by simpa using this
  apply card_le_card_of_injOn p
  · intro i hi
    obtain ⟨_,hc⟩ := mem_filter.mp hi
    have h0 := (encoded i).1
    have h1 := (encoded i).2.2.2.1
    apply mem_range.mpr
    unfold L at *
    omega
  · intro i hi j hj h
    obtain ⟨_,hc⟩ := mem_filter.mp hi
    obtain ⟨_,hd⟩ := mem_filter.mp hj
    obtain ⟨hp,hL,hL',hne,_⟩ := encoded i
    exact (encoding_bijective _ _ hp hL hL' hne).unique ⟨rfl,rfl⟩ ⟨h.symm,hd.trans hc.symm⟩

def pDiff (p x : ℕ) : ℤ := (x:ℤ)-p

private theorem ap_pDiff (p l n : ℕ) :
    2*((List.range' l n).map (pDiff p)).sum =
      (n:ℤ)*(2*(l:ℤ)+n-1-2*p) := by
  let q : Length827Grid.Poly := ⟨-(p:ℤ),1,0⟩
  have H := Length827Grid.telescope q l n
  have he : Length827Grid.eval q = pDiff p := by ext i; simp [q,Length827Grid.eval,pDiff];ring
  rw [he] at H
  unfold Length827Grid.primitive6 q at H
  push_cast at H
  have h3 : (3:ℤ)*(2*((List.range' l n).map (pDiff p)).sum -
      (n:ℤ)*(2*(l:ℤ)+n-1-2*p)) = 0 := by linear_combination H
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (by norm_num))

private theorem strict_top_interval_sum {U : Hidden} {t : Site}
    {l n : ℕ} (hvalid : ∀ k ∈ List.range' l n, k < 827)
    (hmem : ∀ i : Site, c i = L → (0 < g U i ↔ p i ∈ List.range' l n)) :
    (∑ i ∈ (live L U).filter (fun i => c i=L), labelZ i * pDiff (p t) (p i)) =
      ((List.range' l n).map (pDiff (p t))).sum := by
  classical
  rw [←slice_sum (k:=L) (by decide) le_rfl (List.range' l n)
    (by simp [List.nodup_range']) (fun r hr => by have := hvalid r hr; unfold L;omega)]
  let H := stratum (n:=L) L
  have hf : (live L U).filter (fun i => c i=L) = H.filter (fun i => p i ∈ List.range' l n) := by
    ext i
    rw [mem_filter,mem_filter,stratum_iff,mem_live]
    exact ⟨fun ⟨hg,hc⟩ => ⟨hc,(hmem i hc).mp hg⟩,
      fun ⟨hc,hg⟩ => ⟨(hmem i hc).mpr hg,hc⟩⟩
  change _ = ∑ i ∈ H, if p i ∈ List.range' l n then pDiff (p t) (p i) else 0
  rw [←sum_filter,hf]
  apply sum_congr rfl
  intro i hi
  have hh : i ∈ H ∧ p i ∈ List.range' l n := (mem_filter (s:=H) (p:=fun j : Site => p j ∈ List.range' l n)).mp hi
  rw [top_label (stratum_iff.mp hh.1),one_mul]

open private MAIS.CoinLine.Parity.SingleTail.top_price from ParitySingleTopZero in
private theorem strict_top_dvd_contradiction {U : Hidden} {t : Site}
    (ht : g U t = 0) (hc : c t = L) (htop : ∃ i : Site, c i=L ∧ 0 < g U i)
    (hP : (1361:ℤ) ∣ ∑ i ∈ (live L U).filter (fun i => c i=L), labelZ i * pDiff (p t) (p i)) : False := by
  let p0 := p t
  have hp0 : p0 < 827 := by
    have hle := (encoded t).1
    have hne := (encoded t).2.2.2.1
    rw [hc] at hne
    unfold p0 L at *;omega
  obtain ⟨i,hic,hi⟩ := htop
  have price (i : Site) (h : c i = L) : g U i = U.2.1*((p i:ℝ)-p t) :=
    MAIS.CoinLine.Parity.SingleTail.top_price ht hc h
  have hne : U.2.1 ≠ 0 := by
    intro hh
    rw [price i hic,hh,zero_mul] at hi
    exact hi.false
  have cancel (n : ℕ) (hn : 0<n) (hn' : n≤827) :
      ¬(1361:ℤ) ∣ (n:ℤ)*(n+1) := by
    intro hh
    have hp : Prime (1361:ℤ) := Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 1361)
    rcases hp.dvd_mul.mp hh with ⟨x,hx⟩|⟨x,hx⟩ <;> omega
  rcases lt_or_gt_of_ne hne with hs|hs
  · have hm (j : Site) (hj : c j=L) : 0 < g U j ↔ p j ∈ List.range' 0 p0 := by
      rw [price j hj,Length827Grid.interval,zero_add,mul_pos_iff]
      simp only [not_lt_of_ge hs.le,false_and,false_or,hs,Nat.zero_le,true_and,
        sub_neg,Nat.cast_lt,p0]
    have hpsum := strict_top_interval_sum (t:=t) (l:=0) (n:=p0)
      (fun k hk => ((Length827Grid.interval ..).mp hk).2.trans_le (by omega)) hm
    rw [hpsum] at hP
    have hh := dvd_mul_of_dvd_right hP (2:ℤ)
    rw [ap_pDiff] at hh
    have h0 : 0 < p0 := by have H := (Length827Grid.interval ..).mp ((hm i hic).mp hi);omega
    apply cancel p0 h0 (by omega)
    have h := dvd_neg.mpr hh
    convert h using 1
    unfold p0
    ring
  · let n := 826-p0
    have hm (j : Site) (hj : c j=L) : 0 < g U j ↔ p j ∈ List.range' (p0+1) n := by
      rw [price j hj,Length827Grid.interval]
      have hpj := (encoded j).1
      have hpj' := (encoded j).2.2.2.1
      have hpL : p j < 827 := by rw [hj] at hpj'; unfold L at *;omega
      rw [mul_pos_iff]
      simp only [hs,true_and,not_lt_of_ge hs.le,false_and,or_false,sub_pos,Nat.cast_lt]
      unfold n p0 at *;omega
    have hpsum := strict_top_interval_sum (t:=t) (l:=p0+1) (n:=n)
      (fun k hk => by have H := (Length827Grid.interval ..).mp hk; unfold n at H; omega) hm
    rw [hpsum] at hP
    have hh := dvd_mul_of_dvd_right hP (2:ℤ)
    rw [ap_pDiff] at hh
    have h0 : 0 < n := by have H := (Length827Grid.interval ..).mp ((hm i hic).mp hi);omega
    apply cancel n h0 (by unfold n;omega)
    have hcast : (n:ℤ) = 826-(p0:ℤ) := by unfold n;omega
    convert hh using 1
    push_cast
    unfold p0 at *
    rw [hcast]
    ring

theorem no_parallel_strict_top {U : Hidden} {t : Site} (ht : g U t =0)
    (htop : ∃ i : Site, c i=L ∧ 0<g U i) (s : ℝ) :
    gradient0 (live L U) ≠ s • headVec t := by
  intro h
  let F := live L U
  let A := F.filter (fun i => c i=L)
  have hc : (∑ i ∈ F, weight eps i/2*label i*((c i:ℝ)-c t)) = 0 := by
    have h0 := congrArg Prod.fst h
    have h2 := congrArg (fun x : Hidden => x.2.2) h
    simp only [gradient0,headVec,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one] at h0 h2
    simp only [mul_sub,sum_sub_distrib,←sum_mul]
    change (∑ i ∈ live L U, weight eps i/2*label i*(c i:ℝ)) -
      (∑ i ∈ live L U, weight eps i/2*label i)*(c t:ℝ) = 0
    rw [h0,h2,sub_self]
  have hp : (∑ i ∈ F, weight eps i/2*label i*(pDiff (p t) (p i):ℝ)) = 0 := by
    have h0 := congrArg Prod.fst h
    have h1 := congrArg (fun x : Hidden => x.2.1) h
    simp only [gradient0,headVec,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one] at h0 h1
    unfold pDiff
    push_cast
    simp only [mul_sub,sum_sub_distrib,←sum_mul]
    change (∑ i ∈ live L U, weight eps i/2*label i*(p i:ℝ)) -
      (∑ i ∈ live L U, weight eps i/2*label i)*(p t:ℝ) = 0
    rw [h0,h1,sub_self]
  have hc' := top_projection_mod F (fun i => (c i:ℤ)-c t) (by push_cast;exact hc)
  have hp' := top_projection_mod F (fun i => pDiff (p t) (p i)) hp
  have hsum : (∑ i ∈ A, labelZ i*((c i:ℤ)-c t)) = (A.card:ℤ)*(827-(c t:ℤ)) := by
    trans (∑ _i ∈ A, ((827:ℤ)-(c t:ℤ)))
    · refine sum_congr rfl fun i hi => ?_
      have hh := (mem_filter.mp hi).2
      simp only [top_label hh,one_mul,hh,L,Nat.cast_ofNat]
    · rw [sum_const,nsmul_eq_mul]
  have hcnt : A.card ≤ 827 := top_card_bound F
  have hpos : 0 < A.card := by
    obtain ⟨i,hi,hg⟩ := htop
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_live.mpr hg,hi⟩⟩
  have hc0 : c t ≤ 827 := (encoded t).2.2.1
  change (1361:ℤ) ∣ ∑ i ∈ A, labelZ i*((c i:ℤ)-c t) at hc'
  rw [hsum] at hc'
  have hN : 1361 ∣ A.card*(827-c t) := by
    have hcast : ((827-c t:ℕ):ℤ) = (827:ℤ)-c t := by exact Nat.cast_sub hc0
    rw [←hcast,←Nat.cast_mul] at hc'
    exact_mod_cast hc'
  have hp1361 : Nat.Prime 1361 := by norm_num
  have hcTop : c t = L := by
    change c t=827
    rcases hp1361.dvd_mul.mp hN with h|h
    · have hh := Nat.le_of_dvd hpos h
      omega
    · by_contra hh
      have hpos : 0 < 827-c t := by omega
      have hle := Nat.le_of_dvd hpos h
      omega
  exact strict_top_dvd_contradiction ht hcTop htop hp'

#print axioms no_parallel_strict_top
end MAIS.CoinLine.Parity.SingleTail
