import ParityOppositeNeutralSupport
import ParityOppositeNeutralBudget

/-! A small verified header decomposition for the remaining finite
off-top equal-norm audit, using only the true top support and charges. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Mixed Finset
open MAIS.CoinLine.Parity.Original
attribute [local irreducible] live stratum
set_option maxRecDepth 4096

open private MAIS.CoinLine.Parity.SingleTail.row_moment_poly from ParityOppositeNeutralBudget in
theorem top_affine_charge {U : Hidden} {t : Site} {l n : ℕ}
    (hvalid : ∀ j∈List.range' l n, j<827)
    (hSupport : ∀ i : Site, c i=L → (0<g U i ↔ p i∈List.range' l n)) :
    2*(∑ i ∈ (live L U).filter (fun i => c i=L),cellZ t i) =
      (n:ℤ)*(2+1654*(c t:ℤ)+(p t:ℤ)*(2*(l:ℤ)+n-1)) := by
  have hT := slice_sum (k:=L) (by decide) le_rfl (List.range' l n)
    (by simp [List.nodup_range']) (fun j hj => by have h := hvalid j hj; unfold L;omega)
    (fun j => (1:ℤ)+(p t:ℤ)*j+(c t:ℤ)*827)
  have hSet : ((live L U).filter (fun i => c i=L)) =
      (stratum (n:=L) L).filter (fun i => p i∈List.range' l n) := by
    ext i
    rw [mem_filter,mem_filter,stratum_iff,mem_live]
    exact ⟨fun ⟨hg,hc⟩ => ⟨hc,(hSupport i hc).mp hg⟩,
      fun ⟨hc,hg⟩ => ⟨(hSupport i hc).mpr hg,hc⟩⟩
  have hE : ∑ i ∈ (live L U).filter (fun i => c i=L),cellZ t i =
      ∑ i ∈ stratum (n:=L) L, if p i∈List.range' l n then
        (1:ℤ)+(p t:ℤ)*p i+(c t:ℤ)*827 else 0 := by
    rw [hSet,←sum_filter]
    apply sum_congr rfl
    intro i hi
    obtain ⟨hs,hp'⟩ := mem_filter.mp hi
    have hc := stratum_iff.mp hs
    have hp := hvalid (p i) hp'
    have hpL : p i<c i := by rw [hc]; exact hp
    unfold cellZ labelZ dotZ
    rw [if_pos hpL,one_mul,hc]
    unfold L
    ring
  rw [hE,hT]
  have hh : 2*((List.range' l n).map (fun j : ℕ => (1:ℤ)+(p t:ℤ)*j+(c t:ℤ)*827)).sum =
      2*(n:ℤ)*(1+(c t:ℤ)*827)+(p t:ℤ)*(n:ℤ)*(2*(l:ℤ)+n-1) :=
    MAIS.CoinLine.Parity.SingleTail.row_moment_poly (p t) (c t) 827 l n
  linear_combination hh

theorem off_top_header {U : Hidden} {t : Site} (ht : g U t=0)
    (huniq : ∀ j, j≠t → g U j≠0) (hOff : c t≠L)
    (hTop : ∃ i : Site, c i=L ∧ 0<g U i)
    (hEq : size (gradient0 (live L U))=size (gradient0 (insert t (live L U)))) :
    ∃ n u : ℕ, 0<n ∧ n≤827 ∧ (u=n-1 ∨ u=1653-n) ∧
      (308947:ℤ)∣(n:ℤ)*(2+1654*(c t:ℤ)+(p t:ℤ)*u) := by
  obtain ⟨n,hn,hnL,h⟩ := top_support_chart ht huniq hOff hTop
  have hn' : n≤827 := hnL
  have hdv := dvd_top_of_equal_size (show t∉live L U by rw [mem_live,ht]; exact lt_irrefl _) hEq
  rw [if_neg hOff,add_zero] at hdv
  rcases h with ⟨_,_,_,hs⟩|⟨_,_,_,hs⟩
  · refine ⟨n,1653-n,hn,hn',.inr rfl,?_⟩
    have hG := top_affine_charge (U:=U) (t:=t) (l:=L-n) (n:=n)
      (fun j hj => by have H := (Length827Grid.interval ..).mp hj; unfold L at *; omega) ?_
    · rw [hG] at hdv
      have he : 2*((L-n:ℕ):ℤ)+(n:ℤ)-1=((1653-n:ℕ):ℤ) := by
        have h0 : ((L-n:ℕ):ℤ)=(827:ℤ)-n := by unfold L at *; omega
        have h1 : ((1653-n:ℕ):ℤ)=(1653:ℤ)-n := by omega
        rw [h0,h1]
        ring
      rwa [he] at hdv
    · intro j hj
      rw [hs j hj,Length827Grid.interval]
      have hp := top_strict_prices_lt j hj
      omega
  · refine ⟨n,n-1,hn,hn',.inl rfl,?_⟩
    have hG := top_affine_charge (U:=U) (t:=t) (l:=0) (n:=n)
      (fun j hj => by have H := (Length827Grid.interval ..).mp hj; omega) ?_
    · rw [hG] at hdv
      have he : 2*((0:ℕ):ℤ)+(n:ℤ)-1=((n-1:ℕ):ℤ) := by omega
      rwa [he] at hdv
    · intro j hj
      simp only [hs j hj,Length827Grid.interval,Nat.zero_le,true_and,zero_add]

theorem compact_regular_header {n u p c : ℕ} (hn : 0<n) (hn' : n≤827)
    (hu : u≤1652) (hp : p≤827) (hc : c≤826)
    (hReg : ¬ (227:ℤ)∣(n:ℤ))
    (hD : (308947:ℤ)∣(n:ℤ)*(2+1654*(c:ℤ)+(p:ℤ)*u)) :
    ∃ j : ℤ, 1≤j ∧ j≤8 ∧ 2+1654*(c:ℤ)+(p:ℤ)*u=308947*j := by
  let X : ℤ := 2+1654*(c:ℤ)+(p:ℤ)*u
  have d227 : (227:ℤ)∣308947 := ⟨1361,by norm_num⟩
  have d1361 : (1361:ℤ)∣308947 := ⟨227,by norm_num⟩
  have p227 : Prime (227:ℤ) := Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 227)
  have p1361 : Prime (1361:ℤ) := Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 1361)
  have hsmall : ¬ (1361:ℤ) ∣ (n:ℤ) := by intro h; obtain ⟨j,hj⟩ := h; omega
  have h0 : (227:ℤ)∣X := (p227.dvd_mul.mp (d227.trans hD)).resolve_left hReg
  have h1 : (1361:ℤ)∣X := (p1361.dvd_mul.mp (d1361.trans hD)).resolve_left hsmall
  obtain ⟨y,hy⟩ := h0
  rw [hy] at h1
  obtain ⟨j,hj⟩ := (p1361.dvd_mul.mp h1).resolve_left (by norm_num)
  rw [hj] at hy
  have hPos : 0<X := by unfold X; positivity
  have hp' : (p:ℤ)≤827 := by exact_mod_cast hp
  have hu' : (u:ℤ)≤1652 := by exact_mod_cast hu
  have hc' : (c:ℤ)≤826 := by exact_mod_cast hc
  have hB : X<308947*9 := by
    unfold X
    nlinarith only [mul_le_mul hp' hu' (by positivity : 0≤(u:ℤ)) (by norm_num : (0:ℤ)≤827),hc']
  have hEq : X=308947*j := by rw [hy]; ring
  exact ⟨j,by omega,by omega,hEq⟩

#print axioms off_top_header
#print axioms compact_regular_header
end MAIS.CoinLine.Parity.SingleTail
