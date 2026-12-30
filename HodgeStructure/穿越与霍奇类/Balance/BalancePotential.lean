import BalanceCut

namespace JointSlope
open Finset
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}

theorem lower (hm : stable E m) (hu : rising E u)
    (hx : ∃ i j, u i < u j) : (∑ i, m i * u i) < 0 := by
  obtain ⟨a,b,h⟩ := hx
  obtain ⟨k,_,hk⟩ := exists_min_image univ u ⟨a,mem_univ a⟩
  let v (i : I) := u i-u k
  have hv : rising E v :=
    fun i j hij => sub_le_sub (hu i j hij) le_rfl
  have h0 : ∀ i, 0 ≤ v i := fun i => sub_nonneg.mpr (hk i (mem_univ _))
  have hb : (pos v).Nonempty :=
    ⟨b,(onPos b).mpr (sub_pos.mpr (lt_of_le_of_lt (hk a (mem_univ _)) h))⟩
  have h1 := levels hm hv h0 ⟨k,sub_self _⟩ hb
  simpa only [v,mul_sub,sum_sub_distrib,←sum_mul,hm.1,zero_mul,sub_zero] using h1

theorem strictDual (h0 : ∑ i, m i = 0) :
    stable E m ↔ ∀ v, rising E v → (∃ i j, v i < v j) → (∑ i, m i * v i) < 0 := by
  refine ⟨fun h _ => lower h,fun h => ⟨h0,?_⟩⟩
  classical
  intro S hs hne hpro
  let v (i : I) : ℝ := if i ∈ S then 1 else 0
  have hv : rising E v := by
    intro i j hij
    by_cases hi : i ∈ S
    · simp [v,hi,hs i j hij hi]
    · by_cases hj : j ∈ S <;> simp [v,hi,hj]
  obtain ⟨j,hj⟩ := hne
  have hx : ∃ i, i ∉ S := by
    by_contra! hh
    exact hpro (eq_univ_iff_forall.mpr hh)
  obtain ⟨i,hi⟩ := hx
  have he := h v hv ⟨i,j,by simp [v,hi,hj]⟩
  simpa [v, mul_ite,←sum_filter] using he

theorem rigid (hm : stable E m) (hu : rising E u)
    (hp : 0 ≤ ∑ i, m i * u i) (i j : I) : u i = u j := by
  have hf := fun i j (h : u i < u j) => (lower hm hu ⟨i,j,h⟩).not_ge hp
  exact le_antisymm (not_lt.mp (hf j i)) (not_lt.mp (hf i j))

theorem nonpos (hm : stable E m) (hu : rising E u) : (∑ i, m i * u i) ≤ 0 := by
  by_contra! hp
  cases isEmpty_or_nonempty I with
  | inl => simp at hp
  | inr he =>
    obtain ⟨j⟩ := he
    have h : (∑ i, m i * u i) = 0 := by
      calc
        _ = ∑ i, m i * u j := sum_congr rfl (fun i _ => congrArg _ (rigid hm hu hp.le i j))
        _ = 0 := by rw [←sum_mul,hm.1,zero_mul]
    exact hp.ne h.symm

end
end JointSlope
