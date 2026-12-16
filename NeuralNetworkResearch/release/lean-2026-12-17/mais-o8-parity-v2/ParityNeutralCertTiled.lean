import ParityNeutralCertStrip
import ParityNeutralCertWindow
import ParityHeaderCert

noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail.Neutral
open Mixed Finset
open MAIS.CoinLine.Parity.Original
attribute [local irreducible] live
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem threshold_cast' (p c : ℕ) (r : ℤ) (k : ℕ) (hD : (denom c:ℝ)≠0) :
    (threshold p c r k:ℝ)=
      ((p:ℝ)-(r:ℝ)/(denom c:ℝ)*((k:ℝ)-c))*(denom c:ℝ) := by
  unfold threshold
  push_cast
  field_simp [hD]
  <;> ring

theorem Smin_cast' (p c : ℕ) (l u : ℤ) (z : NeutralStrip) (hD : 0<(denom c:ℝ)) :
    (Smin p c l u z:ℝ)=cutLow p c ((l:ℝ)/denom c) ((u:ℝ)/denom c) z.a (stripEnd z) * denom c := by
  simp only [Smin,Int.cast_min,threshold_cast' _ _ _ _ hD.ne',cutLow,min_mul_of_nonneg _ _ hD.le]

theorem Smax_cast' (p c : ℕ) (l u : ℤ) (z : NeutralStrip) (hD : 0<(denom c:ℝ)) :
    (Smax p c l u z:ℝ)=cutHigh p c ((l:ℝ)/denom c) ((u:ℝ)/denom c) z.a (stripEnd z) * denom c := by
  simp only [Smax,Int.cast_max,threshold_cast' _ _ _ _ hD.ne',cutHigh,max_mul_of_nonneg _ _ hD.le]

theorem tight_to_guard {t : Site} {s : Bool} {n : ℕ} {z : NeutralStrip} (hD : 0<(denom (c t):ℝ))
    (h : Tight s (p t) (c t) n z) :
    StripGuard t ((lower s (p t) (c t) n:ℝ)/denom (c t))
        ((upper s (p t) (c t) n:ℝ)/denom (c t)) s z := by
  let P := p t
  let C := c t
  let l := lower s P C n
  let u := upper s P C n
  let lo := cutLow P C ((l:ℝ)/denom C) ((u:ℝ)/denom C) z.a (stripEnd z)
  let hi := cutHigh P C ((l:ℝ)/denom C) ((u:ℝ)/denom C) z.a (stripEnd z)
  have hlo : (Smin P C l u z:ℝ)=lo*denom C := Smin_cast' P C l u z hD
  have hhi : (Smax P C l u z:ℝ)=hi*denom C := Smax_cast' P C l u z hD
  cases s
  · have h0 : ((z.must:ℝ)*(denom C:ℝ))<(Smin P C l u z:ℝ) := by exact_mod_cast h.1
    have h1 : (Smax P C l u z:ℝ)≤((z.may:ℝ)+1)*(denom C:ℝ) := by exact_mod_cast h.2
    rw [hlo] at h0
    rw [hhi] at h1
    exact ⟨lt_of_mul_lt_mul_right h0 hD.le,le_of_mul_le_mul_right h1 hD⟩
  · have h0 : (Smax P C l u z:ℝ)<((z.must:ℝ)*(denom C:ℝ)) := by exact_mod_cast h.1
    have h1 : ((z.may:ℝ)-1)*(denom C:ℝ)≤(Smin P C l u z:ℝ) := by exact_mod_cast h.2
    rw [hhi] at h0
    rw [hlo] at h1
    exact ⟨lt_of_mul_lt_mul_right h0 hD.le,le_of_mul_le_mul_right h1 hD⟩

theorem tiled_le_end {a : ℕ} {T : List NeutralStrip} (h : Tiled a T) : a≤827 := by
  induction T generalizing a with
  | nil => change a=827 at h; omega
  | cons z zs ih =>
    have hz : a+z.m≤827 := ih h.2.2
    omega

def activeFrom (U : Hidden) (a : ℕ) : Finset Site :=
  (live L U).filter (fun i => a≤c i ∧ c i<827)

theorem split_activeFrom {U : Hidden} {t : Site} {a : ℕ} {z : NeutralStrip}
    (hz : z.a=a) (hm : a+z.m≤827) :
    (∑ i∈activeFrom U a,cellZ t i)=
      (∑ i∈activeStrip U z,cellZ t i)+(∑ i∈activeFrom U (a+z.m),cellZ t i) := by
  have H := sum_filter_add_sum_filter_not (activeFrom U a) (fun i => c i<a+z.m) (cellZ t)
  have e0 : (activeFrom U a).filter (fun i => c i<a+z.m)=activeStrip U z := by
    ext i
    simp only [activeFrom,activeStrip,coinRows,mem_filter,auditInterval_mem,hz]
    constructor
    · rintro ⟨⟨hg,ha,_⟩,hz⟩
      exact ⟨hg,ha,hz⟩
    · rintro ⟨hg,ha,hz⟩
      exact ⟨⟨hg,ha,hz.trans_le hm⟩,hz⟩
  have e1 : (activeFrom U a).filter (fun i => ¬c i<a+z.m)=activeFrom U (a+z.m) := by
    ext i
    simp only [activeFrom,mem_filter,not_lt]
    constructor
    · rintro ⟨⟨hg,ha,hc⟩,hr⟩
      exact ⟨hg,hr,hc⟩
    · rintro ⟨hg,hr,hc⟩
      exact ⟨⟨hg,by omega,hc⟩,hr⟩
  rw [e0,e1] at H
  exact H.symm

theorem tiled_charge_bounds {U : Hidden} {t : Site} {s : Bool}
    {a : ℕ} (ha : 1≤a) {T : List NeutralStrip} (h : Tiled a T)
    (hZ : ∀ z∈T, 1≤z.a → stripEnd z≤827 →
      stripLower2 (p t) (c t) s z ≤ 2*(∑ i∈activeStrip U z,cellZ t i) ∧
      2*(∑ i∈activeStrip U z,cellZ t i) ≤ stripUpper2 (p t) (c t) s z) :
    (T.map (stripLower2 (p t) (c t) s)).sum ≤ 2*(∑ i∈activeFrom U a,cellZ t i) ∧
    2*(∑ i∈activeFrom U a,cellZ t i) ≤ (T.map (stripUpper2 (p t) (c t) s)).sum := by
  induction T generalizing a with
  | nil =>
    change a=827 at h
    subst a
    have h0 : activeFrom U 827=∅ := by
      ext i
      simp only [activeFrom,mem_filter,notMem_empty,iff_false]
      omega
    rw [h0]
    simp
  | cons z zs ih =>
    obtain ⟨hz,hm,ht⟩ : z.a=a ∧ 0<z.m ∧ Tiled (a+z.m) zs := h
    have hend : a+z.m≤827 := tiled_le_end ht
    have hb' : stripEnd z≤827 := by unfold stripEnd; omega
    have ha' : 1≤z.a := hz.symm ▸ ha
    obtain ⟨hl,hu⟩ := hZ z (List.mem_cons_self ..) ha' hb'
    obtain ⟨hlT,huT⟩ := ih (a:=a+z.m) (by omega) ht
      (fun j hj => hZ j (List.mem_cons_of_mem z hj))
    rw [split_activeFrom hz hend]
    simp only [List.map_cons,List.sum_cons]
    constructor
    · linarith only [hl,hlT]
    · linarith only [hu,huT]

theorem from_one_eq_offTop (U : Hidden) :
    activeFrom U 1=(live L U).filter (fun i => c i≠L) := by
  ext i
  have h0 := (encoded i).2.1
  have h1 := (encoded i).2.2.1
  simp only [activeFrom,mem_filter]
  unfold L at *
  exact and_congr_right fun _ => ⟨fun h => by omega,fun h => by omega⟩

theorem physical_table_bounds {U : Hidden} {t : Site} {s : Bool} {n : ℕ}
    {T : List NeutralStrip} (ht : g U t=0) (hD : 0<(denom (c t):ℝ))
    (hor : if s then 0<U.2.1 else U.2.1<0)
    (hl : (lower s (p t) (c t) n:ℝ) < (U.2.2/U.2.1)*(denom (c t):ℝ))
    (hu : (U.2.2/U.2.1)*(denom (c t):ℝ) < (upper s (p t) (c t) n:ℝ))
    (hT : TableCert s (p t) (c t) n T) :
    (T.map (stripLower2 (p t) (c t) s)).sum ≤ 2*(∑ i∈(live L U).filter (fun i => c i≠L),cellZ t i) ∧
    2*(∑ i∈(live L U).filter (fun i => c i≠L),cellZ t i) ≤
      (T.map (stripUpper2 (p t) (c t) s)).sum := by
  rw [←from_one_eq_offTop]
  refine tiled_charge_bounds le_rfl hT.tile ?_
  intro z hz ha hb
  exact original_signed_strip_bounds ht hor
    ((div_lt_iff₀ hD).mpr hl).le
    ((lt_div_iff₀ hD).mpr hu).le
    ha hb (tight_to_guard hD (hT.tight z hz))

#print axioms tight_to_guard
#print axioms tiled_charge_bounds
#print axioms physical_table_bounds
end MAIS.CoinLine.Parity.SingleTail.Neutral
