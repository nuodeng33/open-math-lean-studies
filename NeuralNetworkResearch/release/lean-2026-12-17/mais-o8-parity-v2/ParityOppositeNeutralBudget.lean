import ParityOppositeNeutralTop

/-! Universal conservative negative charge bound on the original grid.
Used only to discard a candidate; it does not assume balanced geometry
or treat a nominal active interval as a trajectory. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Mixed Finset Real
open MAIS.CoinLine.Parity.Original
attribute [local irreducible] live stratum
set_option maxRecDepth 8192

def negativeMoment (t i : Site) : ℤ := if c i<p i then dotZ t i else 0
def negCount (k : ℕ) : ℤ := ((827-k:ℕ):ℤ)
def negPrice2 (k : ℕ) : ℤ := negCount k*(2*(k:ℤ)+negCount k+1)
def negCoin (k : ℕ) : ℤ := negCount k*k

private theorem row_moment_poly (p c k l n : ℕ) :
    2*((List.range' l n).map (fun j : ℕ => (1:ℤ)+(p:ℤ)*j+(c:ℤ)*k)).sum =
      2*(n:ℤ)*(1+(c:ℤ)*k)+(p:ℤ)*(n:ℤ)*(2*(l:ℤ)+n-1) := by
  let q : Length827Grid.Poly := ⟨1+(c:ℤ)*k,p,0⟩
  have H := Length827Grid.telescope q l n
  have he : Length827Grid.eval q = fun (j : ℕ) => (1:ℤ)+(p:ℤ)*j+(c:ℤ)*k := by
    ext j; simp [q,Length827Grid.eval]; ring
  rw [he] at H
  unfold Length827Grid.primitive6 q at H
  push_cast at H
  have h3 : (3:ℤ)*(2*((List.range' l n).map (fun j : ℕ => (1:ℤ)+(p:ℤ)*j+(c:ℤ)*k)).sum -
      (2*(n:ℤ)*(1+(c:ℤ)*k)+(p:ℤ)*(n:ℤ)*(2*(l:ℤ)+n-1))) = 0 := by
    linear_combination H
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (by norm_num))

private theorem negative_row (t : Site) {k : ℕ} (h1 : 1≤k) (h2 : k≤827) :
    2*(∑ i ∈ stratum (n:=L) k, negativeMoment t i) =
        2*negCount k+negPrice2 k*(p t:ℤ)+2*negCoin k*(c t:ℤ) := by
  let l := List.range' (k+1) (827-k)
  have hl : ∀ j ∈ l, j≤L ∧ j≠k := by
    intro j hj
    have H := (Length827Grid.interval ..).mp hj
    unfold L
    omega
  have hS := slice_sum h1 h2 l (by unfold l; simp [List.nodup_range']) hl
    (fun j => (1:ℤ)+(p t:ℤ)*j+(c t:ℤ)*k)
  have hE : (∑ i ∈ stratum (n:=L) k, negativeMoment t i) =
      ∑ i ∈ stratum (n:=L) k, if p i∈l then (1:ℤ)+(p t:ℤ)*p i+(c t:ℤ)*k else 0 := by
    apply sum_congr rfl
    intro i hi
    have hk := stratum_iff.mp hi
    have hp := (encoded i).1
    have hmem : p i∈l ↔ k<p i := by
      unfold l
      rw [Length827Grid.interval]
      unfold L at hp
      omega
    by_cases H : k<p i
    · rw [negativeMoment,hk,if_pos H,if_pos (hmem.mpr H),dotZ,hk]
      ring
    · simp only [negativeMoment,hk,if_neg H,if_neg (fun hh => H (hmem.mp hh))]
  rw [hE,hS]
  change 2*((List.range' (k+1) (827-k)).map (fun j : ℕ => (1:ℤ)+(p t:ℤ)*j+(c t:ℤ)*k)).sum = _
  rw [row_moment_poly]
  unfold negCoin negPrice2 negCount
  push_cast
  ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem neg_moments_totals :
    ((List.range' 1 827).map negCount).sum=341551 ∧
      ((List.range' 1 827).map negPrice2).sum=377072304 ∧
      ((List.range' 1 827).map negCoin).sum=94268076 := by decide +kernel

theorem negative_weighted_grid (t : Site) :
    2*(∑ i : Site,negativeMoment t i) = 683102+377072304*(p t:ℤ)+188536152*(c t:ℤ) := by
  let rows := (List.range' 1 827).toFinset
  have hc : ∀ i ∈ (univ:Finset Site), c i∈rows := by
    intro i _
    exact List.mem_toFinset.mpr ((Length827Grid.interval ..).mpr (by
      have h0 := (encoded i).2.1
      have h1 := (encoded i).2.2.1
      unfold L at h1
      omega))
  rw [←sum_fiberwise_of_maps_to hc,mul_sum]
  have hrow : ∀ k∈rows,
      2*(∑ i ∈ (univ:Finset Site).filter (fun i => c i=k),negativeMoment t i) =
         2*negCount k+negPrice2 k*(p t:ℤ)+2*negCoin k*(c t:ℤ) := by
    intro k hk
    have h := (Length827Grid.interval ..).mp (List.mem_toFinset.mp hk)
    have h0 := negative_row t h.1 (by omega : k≤827)
    simpa only [stratum] using h0
  rw [sum_congr rfl hrow,sum_add_distrib,sum_add_distrib,←mul_sum,←sum_mul,
    ←sum_mul,←mul_sum]
  obtain ⟨h0,h1,h2⟩ := neg_moments_totals
  have hn : (List.range' 1 827).Nodup := by simp [List.nodup_range']
  rw [←List.sum_toFinset _ hn] at h0 h1 h2
  rw [h0,h1,h2]
  ring

theorem equal_size_non_top_budget {M : Finset Site} {t : Site}
    (ht : t∉M) (hT : c t≠L) (hn : size (gradient0 M)=size (gradient0 (insert t M))) :
    2*((762364076:ℤ)*(∑ i ∈ M.filter (fun i => c i=L),cellZ t i)) -
      308947*(683102+377072304*(p t:ℤ)+188536152*(c t:ℤ))≤ -308947*cellZ t t := by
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
  have h := equal_size_integer_identity ht hn
  rw [if_neg hT,add_zero] at h
  change 308947*(2*(∑ i ∈ M,cellZ t i)+cellZ t t)+762055129*(2*(∑ i ∈ Top,cellZ t i))=0 at h
  rw [←hsplit] at h
  have hGrid := negative_weighted_grid t
  change 2*((762364076:ℤ)*(∑ i ∈ Top,cellZ t i)) -
      308947*(683102+377072304*(p t:ℤ)+188536152*(c t:ℤ))≤ -308947*cellZ t t
  linarith only [h,hGrid,hB]

#print axioms negative_weighted_grid
#print axioms equal_size_non_top_budget
end MAIS.CoinLine.Parity.SingleTail
