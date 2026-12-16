import ParitySingleAway
import ParityRay
import Mathlib.Data.Nat.Prime.Int

/-! Original weights, no exhaustive orientation search: an exact modular
obstruction rules out zero active normal slope when the tied site is top. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Finset Mixed
open MAIS.CoinLine.Parity.Original
attribute [local irreducible] stratum
attribute [local irreducible] live

def dotZ (t i : Site) : ℤ := 1 + (p i:ℤ)*p t + (c i:ℤ)*c t
def cellZ (t i : Site) : ℤ := labelZ i * dotZ t i

theorem zero_implies_mod (M : Finset Site) (t : Site) (h : normal M t = 0) :
    (1361:ℤ) ∣ ∑ i ∈ M.filter (fun i => c i = L), cellZ t i := by
  let G (i : Site) : ℤ :=
    (308947 + if c i = L then 762055129 else 0) * cellZ t i
  let e := eps/(827:ℝ)^2/308947/2
  have he : 0 < e := by unfold e eps; norm_num
  have hx : normal M t = e * (↑(∑ i ∈ M, G i) : ℝ) := by
    rw [normal,Int.cast_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [base_weight,←label_eq]
    unfold G cellZ dotZ e ip x
    push_cast
    split <;> ring
  rw [hx] at h
  have h0 := (mul_eq_zero.mp h).resolve_left he.ne'
  have hz : (∑ i ∈ M, G i) = 0 := by exact_mod_cast h0
  apply weighted_top_mod (∑ i ∈ M, cellZ t i)
  rw [sum_filter,mul_sum,mul_sum,←sum_add_distrib]
  refine Eq.trans ?_ hz
  refine sum_congr rfl fun i _ => ?_
  unfold G
  split <;> ring

def polyTop (p k : ℕ) : ℤ := (1+827^2 : ℤ) + (p:ℤ)*(k:ℤ)

private theorem ap_top (p l n : ℕ) :
    2*((List.range' l n).map (fun i => polyTop p i)).sum =
      (n:ℤ)*(2+2*827^2+(p:ℤ)*(2*(l:ℤ)+n-1)) := by
  let q : Length827Grid.Poly := ⟨1+827^2,p,0⟩
  have H := Length827Grid.telescope q l n
  have he : Length827Grid.eval q = polyTop p := by ext i; simp [q,Length827Grid.eval,polyTop]
  rw [he] at H
  unfold Length827Grid.primitive6 q at H
  push_cast at H
  have h3 : (3:ℤ)*(2*((List.range' l n).map (polyTop p)).sum -
      (n:ℤ)*(2+2*827^2+(p:ℤ)*(2*(l:ℤ)+n-1))) = 0 := by linear_combination H
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (by norm_num))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem no_roots :
    ∀ x : Fin 827, ¬(1361:ℤ) ∣ (x.val:ℤ)^2+2+2*827^2 ∧
      ¬(1361:ℤ) ∣ (x.val:ℤ)^2+826*x.val+2+2*827^2 := by
  decide +kernel

private theorem no_top_factor {n p : ℕ} (hn : 0 < n) (hn' : n ≤ 827) (hp : p < 827) :
    ¬(1361:ℤ) ∣ (n:ℤ)*((p:ℤ)^2+2+2*827^2) ∧
    ¬(1361:ℤ) ∣ (n:ℤ)*((p:ℤ)^2+826*p+2+2*827^2) := by
  have prime : Prime (1361:ℤ) := Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 1361)
  have hn0 : ¬(1361:ℤ) ∣ (n:ℤ) := by
    intro hh
    obtain ⟨k,hk⟩ := hh
    omega
  exact ⟨fun h => (no_roots ⟨p,hp⟩).1 ((prime.dvd_mul.mp h).resolve_left hn0),
    fun h => (no_roots ⟨p,hp⟩).2 ((prime.dvd_mul.mp h).resolve_left hn0)⟩

private theorem top_mem {U : Hidden} {t : Site}
    (ht : g U t = 0) (huniq : ∀ j, j ≠ t → g U j ≠ 0)
    (i : Site) : i ∈ insert t (live L U) ↔ 0 ≤ g U i := by
  classical
  by_cases h : i=t
  · subst i; simp [ht]
  · simp only [mem_insert,h,false_or,mem_live]
    exact ⟨le_of_lt,fun h' => lt_of_le_of_ne h' (huniq i h).symm⟩

private theorem top_price {U : Hidden} {t : Site} (ht : g U t = 0)
    (htc : c t = L) {i : Site} (hic : c i = L) :
    g U i = U.2.1*((p i:ℝ)-p t) := by
  simp only [g,gate,x,htc,hic] at ht ⊢
  linear_combination ht

set_option maxRecDepth 4096 in
private theorem top_sum {U : Hidden} {t : Site} (ht : g U t = 0)
    (huniq : ∀ j, j ≠ t → g U j ≠ 0) (htc : c t = L)
    {l n : ℕ} (hvalid : ∀ r ∈ List.range' l n, r < 827)
    (hmem : ∀ i : Site, c i = L →
      (0 ≤ g U i ↔ p i ∈ List.range' l n)) :
    (∑ i ∈ (insert t (live L U)).filter (fun i => c i = L), cellZ t i) =
      ((List.range' l n).map (fun p => polyTop (Mixed.p t) p)).sum := by
  classical
  rw [←slice_sum (k:=L) (by decide) le_rfl (List.range' l n)
    (by simp [List.nodup_range']) (fun r hr => by have := hvalid r hr; unfold L;omega)]
  let H := stratum (n:=L) L
  let J := insert t (live L U)
  have hf : J.filter (fun i => c i = L) = H.filter (fun i => p i ∈ List.range' l n) := by
    ext i
    rw [mem_filter,mem_filter,stratum_iff,top_mem ht huniq]
    constructor
    · exact fun ⟨hg,hc⟩ => ⟨hc,(hmem i hc).mp hg⟩
    · exact fun ⟨hc,hg⟩ => ⟨(hmem i hc).mpr hg,hc⟩
  change (∑ i ∈ J.filter (fun i => c i = L), cellZ t i) =
    ∑ i ∈ H, if p i ∈ List.range' l n then polyTop (p t) (p i) else 0 
  rw [←sum_filter,hf]
  apply sum_congr rfl
  intro i hi
  have hh : i ∈ H ∧ p i ∈ List.range' l n := (mem_filter (s:=H) (p:=fun j : Site => p j ∈ List.range' l n)).mp hi
  have hc : c i = L := stratum_iff.mp hh.1
  have hp := hvalid (p i) hh.2
  simp only [cellZ,labelZ,dotZ,hc,htc,polyTop,L,if_pos hp,one_mul]
  push_cast
  ring

theorem top_active_normal_ne_zero {U : Hidden} {t : Site} (ht : g U t = 0)
    (huniq : ∀ j, j ≠ t → g U j ≠ 0) (htc : c t = L)
    (htop : ∃ i : Site, c i = L ∧ 0 < g U i) :
    normal (insert t (live L U)) t ≠ 0 := by
  classical
  intro h0
  let x := p t
  have hx : x < 827 := by
    have hp := (encoded t).1
    have hne := (encoded t).2.2.2.1
    rw [htc] at hne
    unfold x L at *;omega
  have hm := zero_implies_mod (insert t (live L U)) t h0
  obtain ⟨j,hj,hpos⟩ := htop
  have hu : U.2.1 ≠ 0 := by
    intro h
    rw [top_price ht htc hj,h,zero_mul] at hpos
    exact hpos.false
  rcases lt_or_gt_of_ne hu with hb|hb
  · have hsum := top_sum ht huniq htc (l:=0) (n:=x+1)
      (fun r hr => by have h := (Length827Grid.interval ..).mp hr; omega) ?_
    · rw [hsum] at hm
      have H := dvd_mul_of_dvd_right hm (2:ℤ)
      rw [ap_top] at H
      have h1 : (x+1:ℕ) ≤ 827 := by omega
      have h := (no_top_factor (show 0 < x+1 by omega) h1 hx).1
      apply h
      convert H using 1
      push_cast
      unfold x
      ring
    · intro i hic
      rw [top_price ht htc hic,Length827Grid.interval]
      have h1 : 0 ≤ U.2.1*((p i:ℝ)-p t) ↔ (p i:ℝ) ≤ p t := by
        rw [mul_nonneg_iff];constructor
        · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
          · exact False.elim (hb.not_ge h1)
          · linarith
        · intro h;exact Or.inr ⟨hb.le,by linarith⟩
      rw [h1,Nat.cast_le]
      unfold x; omega
  · have hsum := top_sum ht huniq htc (l:=x) (n:=827-x)
      (fun r hr => by have h := (Length827Grid.interval ..).mp hr; omega) ?_
    · rw [hsum] at hm
      have H := dvd_mul_of_dvd_right hm (2:ℤ)
      rw [ap_top] at H
      have h1 : 827-x ≤ 827 := by omega
      have h := (no_top_factor (show 0 < 827-x by omega) h1 hx).2
      apply h
      have hcast : ((827-x:ℕ):ℤ) = 827-(x:ℤ) := by omega
      convert H using 1
      rw [hcast]
      unfold x
      ring
    · intro i hic
      have hp := (encoded i).1
      have hp' := (encoded i).2.2.2.1
      rw [hic] at hp'
      have hpL : p i < 827 := by unfold L at *;omega
      rw [top_price ht htc hic,Length827Grid.interval]
      have h1 : 0 ≤ U.2.1*((p i:ℝ)-p t) ↔ (p t:ℝ) ≤ p i :=
        ⟨fun h => sub_nonneg.mp (nonneg_of_mul_nonneg_right h hb),
          fun h => mul_nonneg hb.le (sub_nonneg.mpr h)⟩
      rw [h1,Nat.cast_le]
      unfold x at *;omega

theorem visible_top_active_normal_ne_zero {η : ℝ} {S : State} {U : Hidden}
    (hv : VisibleEnd η S U) (he : energy (unpack S) ≤ 47/η)
    {t : Site} (ht : g U t = 0) (huniq : ∀ j, j ≠ t → g U j ≠ 0)
    (htc : c t = L) : normal (insert t (live L U)) t ≠ 0 :=
  top_active_normal_ne_zero ht huniq htc (hv.2.2.2.2.2.2.2.2 he)

#print axioms zero_implies_mod
#print axioms top_active_normal_ne_zero
#print axioms visible_top_active_normal_ne_zero
end MAIS.CoinLine.Parity.SingleTail
