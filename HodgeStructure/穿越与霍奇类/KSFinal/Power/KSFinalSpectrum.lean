import KSFinalFilter

namespace KSFinal
noncomputable section

variable {K X I : Type*} [Field K] [AddCommGroup X] [Module K X]

def signLevel (K : Type*) [Field K] (d k : ℕ) : K := 4*(k : K)-2*(d : K)

def signSpectrum (K : Type*) [Field K] (d : ℕ) : List K :=
  (List.range (d+1)).map (signLevel K d)

def signal (K : Type*) [Field K] (d m : ℕ) : K := (m:K)+2*(d:K)-4

theorem signal_separated [CharZero K] (m d : ℕ) (hm : 4 < m) :
    signal K d m ∉ signSpectrum K d := by
  intro h
  obtain ⟨j,hj,he⟩ := List.mem_map.mp h
  have hle := List.mem_range.mp hj
  have he' : (↑(4*j+4) : K) = ↑(m+2*d+2*d) := by
    push_cast
    unfold signal signLevel at he
    calc
      _ = (4*(j:K) - 2*(d:K)) + 4 + 2*(d:K) := by ring
      _ = _ := by rw [he]; ring
  have hh := Nat.cast_injective (R := K) he'
  omega

variable [Fintype I] [DecidableEq I]

theorem sum_signs (s : Finset I) (τ : I → Module.End K X)
    (x : X) (hx : ∀ i, τ i x = if i ∈ s then -x else x) :
    (∑ i : I, τ i x) = ((Fintype.card I : K) - 2*(s.card:K)) • x := by
  have ha (i : I) : τ i x = x - (if i ∈ s then (2 : K) • x else 0) := by
    rw [hx,two_smul]
    split <;> abel
  simp only [ha, Finset.sum_sub_distrib,← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, Finset.card_univ]
  rw [sub_smul,Nat.cast_smul_eq_nsmul, mul_comm, mul_smul,Nat.cast_smul_eq_nsmul]

/-- The rank of the residual sign family does not change the threshold four. -/
theorem signal_formula [Invertible (2 : K)] (τ : I → Module.End K X)
    (sq : ∀ i x, τ i (τ i x) = x) (comm : ∀ i j x, τ i (τ j x) = τ j (τ i x))
    (T P : Module.End K X) (m : ℕ)
    (hid : ∀ x, P (P x) = P x)
    (hcomm : ∀ i x, τ i (P x) = P (τ i x))
    (hT : ∀ x, T x = (m:K) • P x - (2:K) • (∑ i : I, τ i x))
    (hP : ∀ x, (∑ i : I, τ i (P x)) = ((2:K)-(Fintype.card I : K)) • P x) :
    filterRun T (signSpectrum K (Fintype.card I)) =
      filterValue (signal K (Fintype.card I) m) (signSpectrum K (Fintype.card I)) • P := by
  apply isolate τ sq comm
  · intro x
    rw [hT,hid,hP,smul_smul,← sub_smul,signal]
    congr 1
    ring
  intro s x hx
  refine ⟨signLevel K (Fintype.card I) s.card,
    List.mem_map.mpr ⟨s.card, List.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s)),rfl⟩,?_⟩
  have hr (i : I) : τ i (x-P x) = if i ∈ s then -(x-P x) else x-P x := by
    rw [map_sub,hcomm,hx]
    split
    · rw [map_neg,neg_sub_neg,neg_sub]
    · rfl
  rw [hT,map_sub,hid,sub_self,smul_zero,zero_sub,sum_signs s τ _ hr,
    smul_smul,← neg_smul,signLevel]
  congr 1
  ring

end
end KSFinal
