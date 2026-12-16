import ParityNeutralCertRect
import ParityNeutralCertShape

noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail.Neutral
open Mixed Finset
open MAIS.CoinLine.Parity.Original
attribute [local irreducible] live
set_option maxRecDepth 4096

def coinRows (z : NeutralStrip) := auditInterval z.a z.m

def priceCut (suffix : Bool) (w : ℤ) (j : ℕ) : Prop :=
  if suffix then w≤(j:ℤ) else (j:ℤ)≤w

def clippedBox (z : NeutralStrip) (l r : ℤ) :=
  auditBox z.a z.m (priceStart l) (priceCount l r)

theorem clipped_mem {z : NeutralStrip} {l r : ℤ} {k j : ℕ} :
    (k,j) ∈ clippedBox z l r ↔ k∈coinRows z ∧ j≤827 ∧ l≤(j:ℤ) ∧ (j:ℤ)≤r := by
  rw [clippedBox,auditBox,mem_product]
  change (k∈coinRows z ∧ j∈auditInterval (priceStart l) (priceCount l r)) ↔ _
  rw [auditInterval_mem]
  have hS : (priceStart l:ℤ)=max 0 l := Int.toNat_of_nonneg (le_max_left _ _)
  by_cases h : 0≤min 827 r+1-max 0 l
  · have hC : (priceCount l r:ℤ)=min 827 r+1-max 0 l := Int.toNat_of_nonneg h
    have hN0 (x y : ℕ) : x≤y ↔(x:ℤ)≤(y:ℤ) := by simp
    have hN1 (x y : ℕ) : x<y ↔(x:ℤ)<(y:ℤ) := by simp
    rw [hN0 (priceStart l) j,hN1 j (priceStart l+priceCount l r),Int.natCast_add,hS,hC]
    rw [show max 0 l+(min 827 r+1-max 0 l)=min 827 r+1 by ring]
    constructor
    · rintro ⟨hk,hs,ht⟩
      have h1 : (j:ℤ) ≤ min 827 r := by omega
      have h2 : (j:ℤ) ≤ 827 := h1.trans (min_le_left _ _)
      exact ⟨hk,by exact_mod_cast h2,(le_max_right _ _).trans hs,h1.trans (min_le_right _ _)⟩
    · rintro ⟨hk,hj,hl,hr⟩
      have h1 : (j:ℤ) ≤ 827 := by exact_mod_cast hj
      have h2 := le_min h1 hr
      exact ⟨hk,max_le (by positivity) hl,by omega⟩
  · have hC : priceCount l r=0 := by unfold priceCount; omega
    rw [hC,Nat.add_zero]
    constructor
    · intro h
      omega
    · rintro ⟨hk,hj,hl,hr⟩
      have h0 : max 0 l ≤ (j:ℤ) := max_le (by positivity) hl
      have h1 : (j:ℤ) ≤ min 827 r := le_min (by omega) hr
      exact (h (by omega)).elim

theorem clipped_sum_upper {S : Finset Site} {t : Site} {z : NeutralStrip} {l r : ℤ}
    (hs : ∀ i∈S,(c i,p i)∈clippedBox z l r) :
    2*(∑ i∈S,dotAtSite t i) ≤ clippedBox2 (p t) (c t) z l r :=
  box_sum_upper hs

theorem clipped_sum_lower {S : Finset Site} {t : Site} {z : NeutralStrip} {l r : ℤ}
    (hs : ∀ x∈clippedBox z l r,∃ i∈S,(c i,p i)=x) :
    clippedBox2 (p t) (c t) z l r ≤ 2*(∑ i∈S,dotAtSite t i) :=
  box_sum_lower hs

theorem clipped_pos_low {z : NeutralStrip} {s : Bool} {k j : ℕ} :
    (k,j) ∈ clippedBox z (positiveBoxLow s z).1 (positiveBoxLow s z).2 ↔
      k∈coinRows z ∧ j≤827 ∧ j<z.a ∧ priceCut s z.must j := by
  cases s <;> rw [clipped_mem] <;>
    simp [positiveBoxLow,priceCut] <;> omega

theorem clipped_neg_may {z : NeutralStrip} {s : Bool} {k j : ℕ} :
    (k,j) ∈ clippedBox z (negativeBoxMay s z).1 (negativeBoxMay s z).2 ↔
      k∈coinRows z ∧ j≤827 ∧ z.a<j ∧ priceCut s z.may j := by
  cases s <;> rw [clipped_mem] <;>
    simp [negativeBoxMay,priceCut] <;> omega

theorem clipped_pos_may {z : NeutralStrip} {s : Bool} {k j : ℕ} :
    (k,j) ∈ clippedBox z (positiveBoxMay s z).1 (positiveBoxMay s z).2 ↔
      k∈coinRows z ∧ j≤827 ∧ j<stripEnd z ∧ priceCut s z.may j := by
  cases s <;> rw [clipped_mem] <;>
    simp [positiveBoxMay,priceCut] <;> omega

theorem clipped_neg_low {z : NeutralStrip} {s : Bool} {k j : ℕ} :
    (k,j) ∈ clippedBox z (negativeBoxLow s z).1 (negativeBoxLow s z).2 ↔
      k∈coinRows z ∧ j≤827 ∧ stripEnd z<j ∧ priceCut s z.must j := by
  cases s <;> rw [clipped_mem] <;>
    simp [negativeBoxLow,priceCut] <;> omega

def activeStrip (U : Hidden) (z : NeutralStrip) : Finset Site :=
  (live L U).filter (fun i => c i∈coinRows z)

theorem activeStrip_mem {U : Hidden} {z : NeutralStrip} {i : Site} :
    i∈activeStrip U z ↔ 0<g U i ∧ c i∈coinRows z := by
  rw [activeStrip,mem_filter,mem_live]

theorem coinRows_bounds {z : NeutralStrip} {k : ℕ} (hk : k∈coinRows z) :
    z.a≤k ∧ k≤stripEnd z := by
  change k∈auditInterval z.a z.m at hk
  rw [auditInterval_mem] at hk
  unfold stripEnd
  omega

theorem signed_strip_bounds {U : Hidden} {t : Site} {s : Bool} {z : NeutralStrip}
    (ha : 1≤z.a) (hb : stripEnd z≤827)
    (hMust : ∀ i : Site, c i∈coinRows z → priceCut s z.must (p i) → 0<g U i)
    (hMay : ∀ i : Site, c i∈coinRows z → 0<g U i → priceCut s z.may (p i)) :
    stripLower2 (p t) (c t) s z ≤ 2*(∑ i∈activeStrip U z,cellZ t i) ∧
      2*(∑ i∈activeStrip U z,cellZ t i) ≤ stripUpper2 (p t) (c t) s z := by
  classical
  let S := activeStrip U z
  let P := S.filter (fun i => p i<c i)
  let N := S.filter (fun i => c i<p i)
  have same : S.filter (fun i => ¬p i<c i)=N := by
    ext i
    have hne := (encoded i).2.2.2.1
    unfold N
    simp only [mem_filter]
    exact and_congr_right fun _ => ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) hne.symm,fun h => h.not_gt⟩
  have posEq : (∑ i∈P,cellZ t i)=∑ i∈P,dotAtSite t i := by
    apply sum_congr rfl
    intro i hi
    have h := (mem_filter.mp hi).2
    rw [dotAtSite_eq,cellZ,labelZ,if_pos h,one_mul]
  have negEq : (∑ i∈N,cellZ t i)= -(∑ i∈N,dotAtSite t i) := by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have h := (mem_filter.mp hi).2
    rw [dotAtSite_eq,cellZ,labelZ,if_neg h.not_gt,neg_one_mul]
  have diff : (∑ i∈S,cellZ t i)=
      (∑ i∈P,dotAtSite t i)-(∑ i∈N,dotAtSite t i) := by
    have h := sum_filter_add_sum_filter_not S (fun i=>p i<c i) (cellZ t)
    rw [same] at h
    change (∑ i∈P,cellZ t i)+(∑ i∈N,cellZ t i)=_ at h
    rw [posEq,negEq,←sub_eq_add_neg] at h
    exact h.symm
  have pLower : clippedBox2 (p t) (c t) z (positiveBoxLow s z).1 (positiveBoxLow s z).2 ≤
      2*(∑ i∈P,dotAtSite t i) := by
    apply clipped_sum_lower
    rintro ⟨k,j⟩ hh
    obtain ⟨hk,hj,hlt,hcut⟩ := clipped_pos_low.mp hh
    obtain ⟨hk0,hk1⟩ := coinRows_bounds hk
    have hl : j<k := hlt.trans_le hk0
    obtain ⟨i,hip,hic⟩ := (encoding_bijective j k hj (ha.trans hk0) (hk1.trans hb) hl.ne).exists
    have hki : c i∈coinRows z := hic.symm ▸ hk
    refine ⟨i,mem_filter.mpr ⟨activeStrip_mem.mpr ⟨hMust i hki (hip.symm ▸ hcut),hki⟩,?_⟩,
      Prod.ext hic hip⟩
    rwa [hip,hic]
  have nUpper : 2*(∑ i∈N,dotAtSite t i) ≤
      clippedBox2 (p t) (c t) z (negativeBoxMay s z).1 (negativeBoxMay s z).2 := by
    apply clipped_sum_upper
    intro i hi
    obtain ⟨hi0,hi1⟩ := mem_filter.mp hi
    obtain ⟨hg,hc⟩ := activeStrip_mem.mp hi0
    exact clipped_neg_may.mpr ⟨hc,(encoded i).1,(coinRows_bounds hc).1.trans_lt hi1,hMay i hc hg⟩
  have pUpper : 2*(∑ i∈P,dotAtSite t i) ≤
      clippedBox2 (p t) (c t) z (positiveBoxMay s z).1 (positiveBoxMay s z).2 := by
    apply clipped_sum_upper
    intro i hi
    obtain ⟨hi0,hi1⟩ := mem_filter.mp hi
    obtain ⟨hg,hc⟩ := activeStrip_mem.mp hi0
    exact clipped_pos_may.mpr ⟨hc,(encoded i).1,hi1.trans_le (coinRows_bounds hc).2,hMay i hc hg⟩
  have nLower : clippedBox2 (p t) (c t) z (negativeBoxLow s z).1 (negativeBoxLow s z).2 ≤
      2*(∑ i∈N,dotAtSite t i) := by
    apply clipped_sum_lower
    rintro ⟨k,j⟩ hh
    obtain ⟨hk,hj,hlt,hcut⟩ := clipped_neg_low.mp hh
    obtain ⟨hk0,hk1⟩ := coinRows_bounds hk
    have hl : k<j := hk1.trans_lt hlt
    obtain ⟨i,hip,hic⟩ := (encoding_bijective j k hj (ha.trans hk0) (hk1.trans hb) hl.ne').exists
    have hki : c i∈coinRows z := hic.symm ▸ hk
    refine ⟨i,mem_filter.mpr ⟨activeStrip_mem.mpr ⟨hMust i hki (hip.symm ▸ hcut),hki⟩,?_⟩,
      Prod.ext hic hip⟩
    rwa [hip,hic]
  change _≤2*(∑ i∈S,cellZ t i) ∧ 2*(∑ i∈S,cellZ t i)≤_
  rw [diff]
  unfold stripLower2 stripUpper2
  constructor
  · linarith only [pLower,nUpper]
  · linarith only [pUpper,nLower]

def StripGuard (t : Site) (l u : ℝ) (s : Bool) (z : NeutralStrip) : Prop :=
  let lo := cutLow (p t) (c t) l u z.a (stripEnd z)
  let hi := cutHigh (p t) (c t) l u z.a (stripEnd z)
  if s then hi<(z.must:ℝ) ∧ (z.may:ℝ)-1≤lo
  else (z.must:ℝ)<lo ∧ hi≤(z.may:ℝ)+1

theorem original_signed_strip_bounds {U : Hidden} {t : Site} {s : Bool} {z : NeutralStrip}
    {l u : ℝ} (ht : g U t=0) (hs : if s then 0<U.2.1 else U.2.1<0)
    (hl : l≤U.2.2/U.2.1) (hu : U.2.2/U.2.1≤u)
    (ha : 1≤z.a) (hb : stripEnd z≤827) (hG : StripGuard t l u s z) :
    stripLower2 (p t) (c t) s z ≤ 2*(∑ i∈activeStrip U z,cellZ t i) ∧
      2*(∑ i∈activeStrip U z,cellZ t i) ≤ stripUpper2 (p t) (c t) s z := by
  apply signed_strip_bounds ha hb
  all_goals intro i hc hw
  all_goals
    have hh := coinRows_bounds hc
    have h0 : (z.a:ℝ)≤c i := by exact_mod_cast hh.1
    have h1 : (c i:ℝ)≤stripEnd z := by exact_mod_cast hh.2
    cases s <;> simp only [StripGuard,priceCut,if_false,if_true,Bool.false_eq_true] at hs hG hw ⊢
  · have H := (original_strip_guards ht hs.ne hl hu h0 h1).2 hs
    apply H.1
    exact (show (p i:ℝ)≤z.must from by exact_mod_cast hw).trans_lt hG.1
  · have H := (original_strip_guards ht hs.ne' hl hu h0 h1).1 hs
    apply H.1
    exact hG.1.trans_le (show (z.must:ℝ)≤p i from by exact_mod_cast hw)
  · have H := ((original_strip_guards ht hs.ne hl hu h0 h1).2 hs).2 hw
    have hh' : ((p i:ℤ):ℝ)<((z.may+1:ℤ):ℝ) := by push_cast; exact H.trans_le hG.2
    have hI : (p i:ℤ)<z.may+1 := by exact_mod_cast hh'
    omega
  · have H := ((original_strip_guards ht hs.ne' hl hu h0 h1).1 hs).2 hw
    have hh' : ((z.may-1:ℤ):ℝ)<((p i:ℤ):ℝ) := by push_cast; exact hG.2.trans_lt H
    have hI : z.may-1<(p i:ℤ) := by exact_mod_cast hh'
    omega

#print axioms signed_strip_bounds
#print axioms original_signed_strip_bounds
end MAIS.CoinLine.Parity.SingleTail.Neutral
