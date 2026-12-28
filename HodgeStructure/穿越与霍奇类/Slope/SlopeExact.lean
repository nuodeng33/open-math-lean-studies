import SlopeAdvance

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

variable {d w : Seq} {v r μ : ℝ} {l n : ℕ} {S : Set ℕ}

/-- Visit every late interval of length l. -/
def Often (G : ℕ → Prop) (l n : ℕ) : Prop :=
  ∀ q ≥ n, ∃ i, G i ∧ i ≤ q ∧ q < i+l

theorem intervals {G : ℕ → Prop} (hn : G n)
    (hs : ∀ i, G i → ∃ j, G j ∧ i < j ∧ j ≤ i+l) : Often G l n := by
  intro q hq
  let F := (range (q+1)).filter G
  have he : F.Nonempty := ⟨n,mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩⟩
  let i := F.max' he
  have hi : i ∈ F := F.max'_mem he
  obtain ⟨ha,hb⟩ := mem_filter.mp hi
  obtain ⟨j,hj,hh,hh'⟩ := hs i hb
  have ht : q < j := by
    by_contra! h
    exact hh.not_ge (F.le_max' j (mem_filter.mpr ⟨mem_range.mpr (by omega),hj⟩))
  exact ⟨i,hb,Nat.le_of_lt_succ (mem_range.mp ha),ht.trans_le hh'⟩

theorem Advances.le {N : ℕ} (hs : Advances d r μ N l)
    (hv : Ceiling d v) (hr : 0 < r) (hrv : r < v) : μ ≤ v := by
  by_contra! hu
  obtain ⟨n,hn,ha⟩ := hv.record hr hrv N
  let G := fun i => N ≤ i ∧ Record d r i ∧ tilted d μ n ≤ tilted d μ i
  have hG : Often G l n := by
    refine intervals ⟨hn,ha,le_rfl⟩ ?_
    intro i hi
    obtain ⟨j,hj,hj',hrec,hdef⟩ := hs i hi.1 hi.2.1
    exact ⟨j,⟨hi.1.trans hj.le,hrec,hi.2.2.trans hdef⟩,hj,hj'⟩
  obtain ⟨m,hm⟩ := large_mul (sub_pos.mpr hu) (-tilted d μ n)
  obtain ⟨i,hi,_,hj⟩ := hG (n+l+m) (by omega)
  have hdiff := mul_lt_mul_of_pos_left
    (Nat.cast_lt.mpr (show m < i by omega) : (m:ℝ) < i) (sub_pos.mpr hu)
  have he := hi.2.2
  unfold tilted at he hm
  linarith [hv.cap i]

theorem exact_slope (hv : Ceiling d v) (hS : S.Nonempty) (hb : Balance d w S) :
    ∃ l ∈ S, ∃ i ∈ S, i < l ∧ v = jump w l i ∧
      level w v l = level w v i ∧
      (∀ a ∈ S, level w v l ≤ level w v a) ∧
      ∃ r : ℝ, 0 < r ∧ r < v ∧ ∃ N, Advances d r v N l := by
  obtain ⟨l,hl,i,hi,hil,hv',hm,r,hr,hrv,N,hs⟩ := build_slope hv hS hb
  have he := le_antisymm hv' (hs.le hv hr hrv)
  have h₁ := (eq_div_iff (sub_pos.mpr (Nat.cast_lt.mpr hil : (i:ℝ) < l)).ne').mp he
  rw [← he] at hs
  refine ⟨l,hl,i,hi,hil,he,?_,hm,r,hr,hrv,N,hs⟩
  unfold level
  linarith

/-- Every coefficient is charged an integral deficit in the same units. -/
def deficit (d : Seq) (a b n : ℕ) := a*n - b*d n

variable {a b : ℕ}

theorem deficit_value (hv : Ceiling d v)
    (he : v*b = a) (i : ℕ) :
    ((deficit d a b i:ℕ):ℝ) = -(b:ℝ)*tilted d v i := by
  have h₁ := mul_le_mul_of_nonneg_left (hv.cap i) (Nat.cast_nonneg (α := ℝ) b)
  have h₂ : (b:ℝ)*d i ≤ (a:ℝ)*i := by
    rw [← he]
    linarith
  have h₃ : b*d i ≤ a*i := by exact_mod_cast h₂
  rw [deficit,Nat.cast_sub h₃,Nat.cast_mul,Nat.cast_mul,← he]
  unfold tilted
  ring

theorem deficit_order (hv : Ceiling d v) (hb : 0 < b)
    (he : v*b = a) (i j : ℕ) :
    deficit d a b i ≤ deficit d a b j ↔ tilted d v j ≤ tilted d v i := by
  rw [← Nat.cast_le (α := ℝ), deficit_value hv he,deficit_value hv he]
  rw [neg_mul,neg_mul,neg_le_neg_iff,mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hb)]

end PoleSequence
end
