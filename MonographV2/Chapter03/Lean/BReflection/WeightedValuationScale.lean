module
public import BReflection.OddAdicPlace31
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Max
@[expose] public section
namespace MultiplicationBudget.BReflection
noncomputable section

theorem positive_weight_max {ι Γ : Type*} [Fintype ι] [LinearOrderedCommGroupWithZero Γ]
    (w : ι→ℕ) (hw : ∀ i,0<w i) (g : ι→Γ) (hn : ∃ i,g i≠0) :
    ∃ k, g k≠0 ∧ ∀ i, (g i)^(w k) ≤ (g k)^(w i) := by
  classical
  obtain ⟨i₀,hi₀⟩:=hn
  let d : ℕ := ∏ i : ι,w i
  let c : ι→ℕ := fun i=>∏ j ∈ Finset.univ.erase i,w j
  have hd : 0<d := Finset.prod_pos (fun i _=>hw i)
  have hc (i : ι) : 0<c i := Finset.prod_pos (fun j _=>hw j)
  have hcd (i : ι) : c i*w i=d := Finset.prod_erase_mul Finset.univ w (Finset.mem_univ i)
  obtain ⟨k,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun i=>g i ^ c i) ⟨i₀,Finset.mem_univ _⟩
  have hk : g k≠0 := by
    have hp : 0<g k ^ c k := lt_of_lt_of_le (pow_pos (pos_of_ne_zero hi₀) _) (hmax i₀ (Finset.mem_univ _))
    intro hz
    rw [hz,zero_pow (hc k).ne'] at hp
    exact (lt_irrefl _ hp)
  refine ⟨k,hk,?_⟩
  intro i
  have h0 : (g i)^c i ≤ (g k)^c k := hmax i (Finset.mem_univ _)
  have h1 := pow_le_pow_left₀ zero_le h0 (w i*w k)
  have hL : c i*(w i*w k)=w k*d := by rw [←mul_assoc,hcd i,mul_comm]
  have hR : c k*(w i*w k)=w i*d := by calc
    c k*(w i*w k)=(c k*w k)*w i := by ac_rfl
    _=w i*d := by rw [hcd k,mul_comm]
  simp only [←pow_mul,hL,hR] at h1
  have h2 : ((g i)^(w k))^d ≤ ((g k)^(w i))^d := by simpa only [pow_mul] using h1
  exact (pow_le_pow_iff_left₀ zero_le zero_le hd.ne').mp h2

theorem weighted_normalize_from_root {ι L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (w : ι→ℕ) (hw : ∀ i,0<w i) (x : ι→L) (k : ι) (ρ : L)
    (hρ : ρ^(w k)=x k) (hn : x k≠0)
    (hmax : ∀ i, v (x i)^(w k)≤v (x k)^(w i)) :
    ∃ z : ι→v.valuationSubring, (∀ i,x i=ρ^(w i)*(z i:L)) ∧ z k=1 := by
  have hρ0 : ρ≠0 := by
    intro hz; rw [hz,zero_pow (hw k).ne'] at hρ
    exact hn hρ.symm
  have hb (i : ι) : v (x i)≤(v ρ)^(w i) := by
    apply (pow_le_pow_iff_left₀ zero_le zero_le (hw k).ne').mp
    have h := hmax i
    rw [←hρ,map_pow] at h
    simpa only [←pow_mul,Nat.mul_comm] using h
  let z : ι→v.valuationSubring := fun i=>⟨x i/ρ^(w i),by
    change v (x i/ρ^(w i))≤1
    rw [v.map_div,map_pow,div_le_one₀ (pow_pos (pos_of_ne_zero ((map_ne_zero v).mpr hρ0)) _)]
    exact hb i⟩
  refine ⟨z,?_,?_⟩
  · intro i
    change x i=ρ^(w i)*(x i/ρ^(w i))
    field_simp [hρ0]
  · apply Subtype.ext
    change x k/ρ^(w k)=1
    rw [hρ,div_self hn]

theorem weighted_comparison_pow {ι Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (w : ι→ℕ) (g : ι→Γ) (k : ι) (e : ℕ)
    (h : ∀ i,g i^(w k)≤g k^(w i)) : ∀ i,(g i^e)^(w k)≤(g k^e)^(w i) := by
  intro i
  have hh := pow_le_pow_left₀ zero_le (h i) e
  simpa only [←pow_mul,Nat.mul_comm] using hh
#print axioms positive_weight_max
#print axioms weighted_normalize_from_root
#print axioms weighted_comparison_pow
end
end MultiplicationBudget.BReflection
