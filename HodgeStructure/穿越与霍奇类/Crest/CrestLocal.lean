import ShoalLine
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Valuation.ValuationRing

namespace LocalArity
noncomputable section
variable {S R : Type*} [CommRing S] [IsDedekindDomain S] [CommRing R]

theorem local_dvd (P : Ideal S) [P.IsPrime] (x y : S)
    (h : algebraMap S (Localization.AtPrime P) x ∣ algebraMap S (Localization.AtPrime P) y) :
    ∃ s ∉ P, ∃ t, s*y = t*x := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨⟨t,s⟩,he⟩ := IsLocalization.surj P.primeCompl r
  refine ⟨s.val,s.property,t,?_⟩
  apply IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  dsimp only at he
  rw [map_mul,map_mul,hr,← he]
  ring

theorem compare (P : Ideal S) [P.IsPrime] (x y : S) :
    (∃ s ∉ P, ∃ t, s*y = t*x) ∨ (∃ s ∉ P, ∃ t, s*x = t*y) := by
  by_cases hp : P = ⊥
  · by_cases hx : x = 0
    · exact .inr ⟨1,Ideal.IsPrime.one_notMem inferInstance,0,by rw [hx,zero_mul,mul_zero]⟩
    · exact .inl ⟨x,by simpa [hp] using hx,y,mul_comm _ _⟩
  let _ := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hp
    (Localization.AtPrime P)
  exact (ValuationRing.dvd_total _ _).imp (local_dvd P x y) (local_dvd P y x)

omit [IsDedekindDomain S] in
theorem pull_leads (f : R →+* S) (hf : Function.Surjective f) (M : Ideal R) (x y : R)
    (h : ∃ s ∉ M.map f, ∃ t, s*f y = t*f x) :
    leads M f.ker x y := by
  obtain ⟨a,ha,b,hb⟩ := h
  obtain ⟨s,rfl⟩ := hf a
  obtain ⟨t,rfl⟩ := hf b
  exact ⟨s,fun e => ha (Ideal.mem_map_of_mem f e),t,by rw [RingHom.mem_ker,map_sub,
    map_mul,map_mul,hb,sub_self]⟩

theorem through (f : R →+* S) (hf : Function.Surjective f)
    {M : Ideal R} (hM : M.IsMaximal) : branch M f.ker := by
  intro x y
  by_cases hc : f.ker ≤ M
  · let _ := hM.isPrime
    let _ := Ideal.map_isPrime_of_surjective hf hc
    exact (compare (M.map f) (f x) (f y)).imp
      (pull_leads f hf M x y) (pull_leads f hf M y x)
  · obtain ⟨s,hs,hn⟩ := Set.not_subset.mp (show ¬ (f.ker : Set R) ⊆ M from hc)
    exact .inl ⟨s,hn,0,by rw [zero_mul,sub_zero,mul_comm]; exact f.ker.mul_mem_left _ hs⟩

end
end LocalArity
