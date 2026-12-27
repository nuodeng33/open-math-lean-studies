import BReflection.WeightedValuationScale
namespace MultiplicationBudget.BReflection
noncomputable section
theorem positive_weight_max_first {ι Γ : Type*} [Fintype ι] [LinearOrder ι] [LinearOrderedCommGroupWithZero Γ]
    (w : ι→ℕ) (hw : ∀ i,0<w i) (g : ι→Γ) (hn : ∃ i,g i≠0) :
    ∃ k, g k≠0 ∧ (∀ i,g i^(w k)≤g k^(w i)) ∧ (∀ i,i<k→g i^(w k)<g k^(w i)) := by
  classical
  obtain ⟨i₀,hi₀⟩:=hn
  let d : ℕ := ∏ i : ι,w i
  let c : ι→ℕ := fun i=>∏ j ∈ Finset.univ.erase i,w j
  let score : ι→Γ := fun i=>g i^c i
  have hd : 0<d := Finset.prod_pos (fun i _=>hw i)
  have hc (i : ι) : 0<c i := Finset.prod_pos (fun j _=>hw j)
  have hcd (i : ι) : c i*w i=d := Finset.prod_erase_mul Finset.univ w (Finset.mem_univ i)
  obtain ⟨a,_,ha⟩:=Finset.exists_max_image Finset.univ score ⟨i₀,Finset.mem_univ _⟩
  let T:=Finset.univ.filter (fun i=>score i=score a)
  have hT : T.Nonempty := ⟨a,by simp [T]⟩
  let k:=T.min' hT
  have hkT : k∈T := Finset.min'_mem T hT
  have hka : score k=score a := (Finset.mem_filter.mp hkT).2
  have hmax (i : ι) : score i≤score k := by rw [hka]; exact ha i (Finset.mem_univ i)
  have hk : g k≠0 := by
    have hp : 0<g k^c k := lt_of_lt_of_le (pow_pos (pos_of_ne_zero hi₀) _) (hmax i₀)
    intro hz; rw [hz,zero_pow (hc k).ne'] at hp; exact (lt_irrefl _ hp)
  have hstrict (i : ι) (hi : i<k) : score i<score k := by
    apply lt_of_le_of_ne (hmax i)
    intro he
    have hit : i∈T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.trans hka⟩
    exact (not_le_of_gt hi) (Finset.min'_le T i hit)
  refine ⟨k,hk,?_,?_⟩
  · intro i
    have h1 := pow_le_pow_left₀ zero_le (hmax i) (w i*w k)
    have hL : c i*(w i*w k)=w k*d := by rw [←mul_assoc,hcd i,mul_comm]
    have hR : c k*(w i*w k)=w i*d := by calc
      c k*(w i*w k)=(c k*w k)*w i := by ac_rfl
      _=w i*d := by rw [hcd k,mul_comm]
    change (g i^c i)^(w i*w k)≤(g k^c k)^(w i*w k) at h1
    simp only [←pow_mul,hL,hR] at h1
    exact (pow_le_pow_iff_left₀ zero_le zero_le hd.ne').mp (by simpa only [pow_mul] using h1)
  · intro i hi
    have h1 := (pow_lt_pow_iff_left₀ zero_le zero_le (Nat.mul_pos (hw i) (hw k)).ne').mpr (hstrict i hi)
    have hL : c i*(w i*w k)=w k*d := by rw [←mul_assoc,hcd i,mul_comm]
    have hR : c k*(w i*w k)=w i*d := by calc
      c k*(w i*w k)=(c k*w k)*w i := by ac_rfl
      _=w i*d := by rw [hcd k,mul_comm]
    change (g i^c i)^(w i*w k)<(g k^c k)^(w i*w k) at h1
    simp only [←pow_mul,hL,hR] at h1
    exact (pow_lt_pow_iff_left₀ zero_le zero_le hd.ne').mp (by simpa only [pow_mul] using h1)
#print axioms positive_weight_max_first
end
end MultiplicationBudget.BReflection
