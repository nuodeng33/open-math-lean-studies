import SplitMask

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {K I V : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {J : Submodule K (Matrix I I K)}
variable {X Y Z : Matrix I I K}
variable {B : Type*}

theorem blockCenter {b : I → B} (z : B → K) (hx : respects b X) :
    diagonal (z ∘ b) * X = X * diagonal (z ∘ b) := by
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases h : b i = b j
  · simp [h,mul_comm]
  · rw [hx i j h,mul_zero,zero_mul]

theorem invertibleDiag {z : I → K} (hz : ∀ i, z i ≠ 0) :
    Function.Injective (fun X : Matrix I I K => X*diagonal z) := by
  intro X Y h
  ext i j
  have hx := congrArg (fun A : Matrix I I K => A i j) h
  simp only [mul_diagonal] at hx
  exact mul_right_cancel₀ (hz j) hx

variable [CharZero K]
def separates (J : Submodule K (Matrix I I K)) :=
  ∀ i j, i ≠ j → ∃ d : I → K, diagonal d ∈ J ∧ d i ≠ d j

theorem times (hj : jordan J) {d e : I → K} (hd : diagonal d ∈ J) (he : diagonal e ∈ J) :
    diagonal (fun i => d i * e i) ∈ J := by
  have h := hj _ hd _ he
  rw [←(commute_diagonal d e).eq,diagonal_mul_diagonal] at h
  exact halve h

omit [Fintype I] [CharZero K] in
theorem difference (h1 : 1 ∈ J) {d : I → K} (hd : diagonal d ∈ J) (j : I) :
    diagonal (fun k => d k-d j) ∈ J := by
  rw [← diagonal_sub d (fun _ => d j)]
  have he : diagonal (fun _ : I => d j) = d j • (1:Matrix I I K) := by
    ext i k
    by_cases h : i = k <;> simp [h]
  rw [he]
  exact J.sub_mem hd (J.smul_mem (d j) h1)

theorem wipe (h1 : 1 ∈ J) (hj : jordan J) (hs : separates J) (i : I) (t : Finset I) :
    ∃ d : I → K, diagonal d ∈ J ∧ d i ≠ 0 ∧ ∀ j ∈ t, i ≠ j → d j = 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simpa using h1,one_ne_zero,by simp⟩
  | @insert j t _ ih =>
    obtain ⟨d,hd,h0,h⟩ := ih
    by_cases he : i=j
    · subst j
      exact ⟨d,hd,h0,fun k hk hn => h k ((mem_insert.mp hk).resolve_left (Ne.symm hn)) hn⟩
    obtain ⟨e,h1',he'⟩ := hs i j he
    refine ⟨_,times hj hd (difference h1 h1' j),mul_ne_zero h0 (sub_ne_zero.mpr he'),?_⟩
    intro k hk hn
    rcases mem_insert.mp hk with rfl|ha
    · simp
    · simp [h _ ha hn]

theorem isolate (h1 : 1 ∈ J) (hj : jordan J) (hs : separates J) (i : I) :
    single i i 1 ∈ J := by
  obtain ⟨d,hd,h0,h⟩ := wipe h1 hj hs i univ
  have he : diagonal d = d i • single i i 1 := by
    ext x y
    by_cases hi : i = x
    · subst x
      by_cases hy : i = y <;> simp [hy]
    · simp [diagonal_apply,h x (mem_univ _) hi,hi]
  rw [he] at hd
  exact (J.smul_mem_iff h0).mp hd

end
end SignedBlocks
