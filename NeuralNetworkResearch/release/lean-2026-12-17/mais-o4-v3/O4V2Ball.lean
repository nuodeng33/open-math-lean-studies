import O4V2Sublevel
/-! §5.1: the exact paper ball contains an optimizer with margin one.
The objective is the original tied clipped population risk. No fine
point about rank, active set, nonzero pivots or sparsity is assumed. -/
open scoped BigOperators Classical
open Set
namespace MAIS.O4.V2
open Rank O4FirstCap
noncomputable section
variable {n m : ℕ}

def radius (q : ℝ) (W : Net n m) (b : X m) : ℝ :=
  1 + 16*m/3 + (m:ℝ)*(1+16*m/3)^2 -
    q^2 * ((∑ i, ∑ r, (W r i)^2) + ∑ i, (b i)^2)

theorem radius_bound {q : ℝ} (hq : 0 < q) (h1 : q < 1) (W : Net n m) (b : X m)
    (hg : ∀ i, (W.transpose * W) i i ≤ K (1-q))
    (hb : ∀ i, |b i| ≤ 1 + m * K (1-q)) : 1 ≤ radius q W b := by
  have hk : q * K (1-q) = 16/3 := by
    rw [K,sub_sub_cancel]
    field_simp
  have hg' (i : Fin m) : q^2 * (∑ r, (W r i)^2) ≤ 16/3 := by
    have he : (∑ r, (W r i)^2) = (W.transpose * W) i i := by
      simp [Matrix.mul_apply, sq]
    rw [he]
    calc
      _ ≤ q^2 * K (1-q) := mul_le_mul_of_nonneg_left (hg i) (sq_nonneg _)
      _ = q * (16/3) := by rw [sq,mul_assoc,hk]
      _ ≤ 16/3 := by linarith
  have hb' (i : Fin m) : q^2 * (b i)^2 ≤ (1+16*(m:ℝ)/3)^2 := by
    have ha : |q * b i| ≤ 1+16*(m:ℝ)/3 := by
      rw [abs_mul,abs_of_pos hq]
      calc
        _ ≤ q * (1 + m * K (1-q)) := mul_le_mul_of_nonneg_left (hb i) hq.le
        _ = q + m * (16/3) := by rw [mul_add,mul_one,mul_left_comm q,hk]
        _ ≤ _ := by linarith
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ha _
  have hd := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hg' i)
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hb' i)
  simp only [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hd he
  unfold radius
  linarith

theorem attain_inner (n m : ℕ) {q c : ℝ} (hq : 0 < q) (hq' : q < 1) (hc : c ∈ Icc (0:ℝ) 1) :
    ∃ W : Net n m, ∃ b : X m, optimum (1-q) c W b ∧ 1 ≤ radius q W b := by
  have hs := sub_nonneg.mpr hq'.le
  have hu : 1-q < 1 := sub_lt_self _ hq
  obtain ⟨W,b,hg,he⟩ := attainment n m hs hu hc.1 hc.2
  obtain ⟨U,a,hU,hr,hJ⟩ := reduce_weights hs hu hc.1 W b hg Finset.univ
  have hdiag := fun i => hJ i (Finset.mem_univ _)
  have hp : 0 ≤ (m:ℝ)*K (1-q) := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (K_large hs hu))
  refine ⟨U,clipBias (m*K (1-q)) ∘ a,⟨hU,le_antisymm ?_ (cap_lower hU _)⟩,?_⟩
  · exact ((clip_cost hs hu hc.2 hU hdiag a).trans hr).trans_eq he
  · apply radius_bound hq hq' _ _ hdiag
    intro i
    simp only [Function.comp_apply,clipBias]
    exact abs_le.mpr ⟨le_trans (by linarith) (le_max_left _ _),
      max_le (by linarith) (min_le_left _ _)⟩

#print axioms radius_bound
#print axioms attain_inner
end
end MAIS.O4.V2
