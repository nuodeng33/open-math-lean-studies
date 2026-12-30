import ShoalExact

namespace LocalArity
open Finset
noncomputable section
variable {R : Type*} [CommRing R] {ι : Type} [Fintype ι] {M : Ideal R}
  {K : Submodule R (ι → R)}

def near (K : Submodule R (ι → R)) (M : Ideal R) (t : ι → R) : Prop :=
  ∃ s ∉ M, s • t ∈ drop K

theorem detect {v t : ι → R} {i : ι} (hv : v ∈ K) (ht : t ∈ K) (hn : v i ∉ M)
    (hM : M.IsMaximal) (hc : coefficients (drop K) ≤ M)
    (he : ∀ b ∈ M, ∃ s ∉ M, s*b ∈ coefficients (drop K)) :
    near K M t ↔ t i ∈ M := by
  constructor
  · rintro ⟨s,hs,hm⟩
    have h : s * t i ∈ M := hc (entry hm i)
    exact (hM.isPrime.mem_or_mem h).resolve_left hs
  · intro h
    obtain ⟨s,hs,hb⟩ := he (t i) h
    refine ⟨s * v i,hM.isPrime.mul_notMem hs hn,?_⟩
    have hg := (drop K).add_mem ((drop K).smul_mem s (collinear ht hv i))
      (drop_kills hb hv)
    rw [smul_sub,mul_smul,sub_add_cancel] at hg
    rwa [mul_smul]

theorem local_line (hK : coefficients K = ⊤)
    (hM : M.IsMaximal) (hc : coefficients (drop K) ≤ M)
    (he : ∀ b ∈ M, ∃ s ∉ M, s*b ∈ coefficients (drop K)) :
    ∃ v ∈ K, ¬ near K M v ∧ (∀ t ∈ K, ∃ a : R, near K M (t - a • v)) ∧
      (∀ b : R, near K M (b • v) ↔ b ∈ M) := by
  have hx : ¬ pin K M := by
    intro hp
    exact hM.isPrime.one_notMem (min_ideal.mpr hp ((Ideal.eq_top_iff_one _).mp hK))
  unfold pin at hx
  push Not at hx
  obtain ⟨v,hv,i,hi⟩ := hx
  refine ⟨v,hv,fun h => hi ((detect hv hv hi hM hc he).mp h),?_,?_⟩
  · intro t ht
    obtain ⟨s,d,hd,h1⟩ := hM.exists_inv hi
    refine ⟨t i*s,(detect hv (K.sub_mem ht (K.smul_mem _ hv)) hi hM hc he).mpr ?_⟩
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
    have hz := M.mul_mem_left (t i) hd
    rw [eq_sub_of_add_eq' h1] at hz
    simpa [mul_sub] using hz
  · intro b
    rw [detect hv (K.smul_mem _ hv) hi hM hc he,Pi.smul_apply,smul_eq_mul]
    exact ⟨fun h => (hM.isPrime.mem_or_mem h).resolve_right hi,fun h =>
      by rw [mul_comm]; exact M.mul_mem_left _ h⟩

end
end LocalArity
