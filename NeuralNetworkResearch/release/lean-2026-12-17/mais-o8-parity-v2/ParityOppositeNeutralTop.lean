import ParityOppositeNeutralMod

/-! A full arithmetic exclusion of equal squared gradients for a tied
top site. The two actual top intervals reduce to checked one-variable
polynomials; no orientation enumeration is involved. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Mixed Finset Real
open MAIS.CoinLine.Parity.Original
attribute [local irreducible] live stratum
set_option maxRecDepth 4096

def neutralPrefix (p : ℤ) :=
  (p+1)*(2+2*827^2+p^2)-(1+p^2+827^2)
def neutralSuffix (p : ℤ) :=
  (827-p)*(2+2*827^2+p*(826+p))-(1+p^2+827^2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem no_neutral_top_polynomial :
    ∀ p : Fin 827, ¬(308947:ℤ) ∣ neutralPrefix p.val ∧
      ¬(308947:ℤ) ∣ neutralSuffix p.val := by
  decide +kernel

open private MAIS.CoinLine.Parity.SingleTail.top_price from ParitySingleTopZero in
open private MAIS.CoinLine.Parity.SingleTail.top_sum from ParitySingleTopZero in
open private MAIS.CoinLine.Parity.SingleTail.ap_top from ParitySingleTopZero in
theorem equal_size_not_top {U : Hidden} {t : Site} (ht : g U t=0)
    (huniq : ∀ j, j≠t → g U j≠0) (hTop : ∃ i : Site, c i=L ∧ 0<g U i)
    (hEq : size (gradient0 (live L U))=size (gradient0 (insert t (live L U)))) : c t≠L := by
  classical
  intro htc
  let p0 := p t
  let F := live L U
  let G := insert t F
  have hFt : t ∉ F := by change t∉live L U; rw [mem_live,ht]; exact lt_irrefl _
  have hp : p0<827 := by
    have hh := (encoded t).1
    have hn := (encoded t).2.2.2.1
    rw [htc] at hn
    unfold p0 L at *; omega
  have hF' : t ∉ F.filter (fun i => c i=L) := fun h => hFt (mem_filter.mp h).1
  have hGI : G.filter (fun i => c i=L)=insert t (F.filter (fun i => c i=L)) := by
    ext j
    simp only [G,mem_filter,mem_insert]
    constructor
    · rintro ⟨rfl|hj,hc⟩
      · exact .inl rfl
      · exact .inr ⟨hj,hc⟩
    · rintro (rfl|⟨hj,hc⟩)
      · exact ⟨.inl rfl,htc⟩
      · exact ⟨.inr hj,hc⟩
  have hdiv := dvd_top_of_equal_size hFt hEq
  rw [if_pos htc] at hdiv
  have hsum : (∑ i ∈ G.filter (fun i => c i=L),cellZ t i) =
      cellZ t t + ∑ i ∈ F.filter (fun i => c i=L),cellZ t i := by
    rw [hGI,sum_insert hF']
  have hD : (308947:ℤ) ∣
      2*(∑ i ∈ G.filter (fun i => c i=L),cellZ t i)-cellZ t t := by
    rw [hsum]
    convert hdiv using 1
    ring
  have hpTop : p t<c t := by rw [htc]; exact hp
  have hself : cellZ t t=(1:ℤ)+(p0:ℤ)^2+827^2 := by
    unfold cellZ dotZ MAIS.CoinLine.Parity.Original.labelZ
    rw [if_pos hpTop,one_mul,htc]
    unfold p0 L
    ring
  obtain ⟨j,hjc,hj⟩ := hTop
  have hU : U.2.1≠0 := by
    intro hz
    rw [MAIS.CoinLine.Parity.SingleTail.top_price ht htc hjc,hz,zero_mul] at hj
    exact hj.false
  rcases lt_or_gt_of_ne hU with hb|hb
  · have hT := MAIS.CoinLine.Parity.SingleTail.top_sum ht huniq htc (l:=0) (n:=p0+1)
      (fun k hk => by have h := (Length827Grid.interval ..).mp hk; omega) ?_
    · change (∑ i ∈ G.filter (fun i => c i=L),cellZ t i)=_ at hT
      rw [hT,MAIS.CoinLine.Parity.SingleTail.ap_top,hself] at hD
      apply (no_neutral_top_polynomial ⟨p0,hp⟩).1
      convert hD using 1
      unfold neutralPrefix p0
      push_cast
      ring
    · intro i hi
      rw [MAIS.CoinLine.Parity.SingleTail.top_price ht htc hi,Length827Grid.interval]
      have h : 0≤U.2.1*((p i:ℝ)-p t) ↔ (p i:ℝ)≤p t := by
        rw [mul_nonneg_iff]
        constructor
        · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
          · exact (hb.not_ge h1).elim
          · linarith
        · intro h; exact .inr ⟨hb.le,by linarith⟩
      rw [h,Nat.cast_le]
      unfold p0; omega
  · have hT := MAIS.CoinLine.Parity.SingleTail.top_sum ht huniq htc (l:=p0) (n:=827-p0)
      (fun k hk => by have h := (Length827Grid.interval ..).mp hk; omega) ?_
    · change (∑ i ∈ G.filter (fun i => c i=L),cellZ t i)=_ at hT
      rw [hT,MAIS.CoinLine.Parity.SingleTail.ap_top,hself] at hD
      apply (no_neutral_top_polynomial ⟨p0,hp⟩).2
      have hcast : ((827-p0:ℕ):ℤ)=(827:ℤ)-p0 := by omega
      rw [hcast] at hD
      convert hD using 1
      unfold neutralSuffix p0
      ring
    · intro i hi
      have hpi := (encoded i).1
      have hni := (encoded i).2.2.2.1
      rw [hi] at hni
      have hp' : p i<827 := by unfold L at *;omega
      rw [MAIS.CoinLine.Parity.SingleTail.top_price ht htc hi,Length827Grid.interval]
      have h : 0≤U.2.1*((p i:ℝ)-p t) ↔ (p t:ℝ)≤p i :=
        ⟨fun h => sub_nonneg.mp (nonneg_of_mul_nonneg_right h hb),
          fun h => mul_nonneg hb.le (sub_nonneg.mpr h)⟩
      rw [h,Nat.cast_le]
      unfold p0 at *; omega

theorem visible_double_neutral_not_top {η : ℝ} {S : State} {U : Hidden} {t : Site}
    (he : 0<η) (hv : VisibleEnd η S U) (hE : energy (unpack S)≤47/η)
    (ht : g U t=0) (huniq : ∀ j, j≠t → g U j≠0)
    (hF : exponent η U (live L U)=0) (hG : exponent η U (insert t (live L U))=0) :
    c t≠L := by
  have hn : η^2*size (gradient0 (live L U))=η^2*size (gradient0 (insert t (live L U))) := by
    unfold exponent at hF hG
    linarith only [hF,hG]
  exact equal_size_not_top ht huniq (hv.2.2.2.2.2.2.2.2 hE)
    (mul_left_cancel₀ (pow_ne_zero 2 he.ne') hn)

#print axioms equal_size_not_top
#print axioms visible_double_neutral_not_top
end MAIS.CoinLine.Parity.SingleTail
