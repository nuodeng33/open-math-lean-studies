import ShoalDefect

namespace LocalArity
open Finset
noncomputable section
variable {R : Type*} [CommRing R] {ι : Type} [Fintype ι]
  {K : Submodule R (ι → R)}

def drop (K : Submodule R (ι → R)) := localRows K (Fintype.card ι - 1)

theorem moves {K : Submodule R (ι → R)} {t : ι → R} (ht : t ∈ K) (i : ι) (hi : t i = 0) :
    t ∈ drop K := by
  classical
  refine Submodule.subset_span ⟨ht,univ.erase i,?_,?_⟩
  · rw [card_erase_of_mem (mem_univ _),card_univ]
  · intro j hj
    have he : j = i := by
      by_contra hn
      exact hj (mem_erase.mpr ⟨hn,mem_univ _⟩)
    rwa [he]

theorem move_le (K : Submodule R (ι → R)) : drop K ≤ K :=
  Submodule.span_le.mpr fun _ h => h.1

theorem collinear {t v : ι → R} (ht : t ∈ K) (hv : v ∈ K) (i : ι) :
    v i • t - t i • v ∈ drop K := by
  apply moves (K.sub_mem (K.smul_mem (v i) ht) (K.smul_mem (t i) hv)) i
  simp [mul_comm]

omit [Fintype ι] in
theorem entry {t : ι → R} (ht : t ∈ K) (i : ι) : t i ∈ coefficients K :=
  Ideal.subset_span ⟨t,ht,i,rfl⟩

theorem drop_kills {b : R} (hb : b ∈ coefficients (drop K)) {t : ι → R} (ht : t ∈ K) :
    b • t ∈ drop K := by
  let J : Ideal R := (drop K).comap (LinearMap.toSpanSingleton R _ t)
  have h : coefficients (drop K) ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨v,hv,i,rfl⟩
    have hm := collinear ht (move_le K hv) i
    change v i • t ∈ drop K
    exact sub_add_cancel (v i • t) (t i • v) ▸ (drop K).add_mem hm ((drop K).smul_mem (t i) hv)
  exact h hb

theorem kill_iff (hc : coefficients K = ⊤) (b : R) :
    (∀ t ∈ K, b • t ∈ drop K) ↔ b ∈ coefficients (drop K) := by
  refine ⟨fun ha => ?_,fun hb _ ht => drop_kills hb ht⟩
  let J : Ideal R := (coefficients (drop K)).comap (LinearMap.toSpanSingleton R R b)
  have h : coefficients K ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨v,hv,i,rfl⟩
    change v i * b ∈ coefficients (drop K)
    rw [mul_comm]
    exact entry (ha v hv) i
  have h' : (1:R) * b ∈ coefficients (drop K) :=
    h ((Ideal.eq_top_iff_one _).mp hc)
  rwa [one_mul] at h'

theorem chart {v t : ι → R} (hv : v ∈ K) (ht : t ∈ K) (i : ι)
    {s : R} (hs : 1 - s * v i ∈ coefficients (drop K)) :
    t - (s * t i) • v ∈ drop K := by
  have h := (drop K).add_mem (drop_kills hs ht) ((drop K).smul_mem s (collinear ht hv i))
  rw [sub_smul,one_smul,smul_sub,mul_smul,sub_add_sub_cancel] at h
  rwa [mul_smul]

end
end LocalArity
