module

public import MAISO2FastTest
public import MAISO2LogSearch

@[expose] public section

/-! Bounded finite sequential collection at the logarithmic rate, allowing a
random continuation for each vector of estimates. The budget is uniform in
the premise, continuation budget and baseline risk. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}


variable {d η : ℝ}

theorem split_log (he : 0 < η) (hu : η ≤ 1/2) :
    Real.log (1/(η/2)) ≤ 2*Real.log (1/η) := by
  rw [show 1/(η/2) = 2*(1/η) by ring, Real.log_mul (by norm_num) (by positivity)]
  linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 2)
    ((le_div_iff₀ he).mpr (by linarith) : 2 ≤ 1/η)]

theorem fast_cost (hd : 0 < d) (hu : d ≤ 1)
    (hz : ζ ∈ Ico (0:ℝ) (1/2)) (he : 0 < η) (he' : η ≤ Real.exp (-1)) (hl : η ≤ 1/2) :
    ∃ N : ℕ, 0 < (N:ℝ) ∧ (N:ℝ)*(1-2*ζ)^2 ≤ (73/d^2)*Real.log (1/η) ∧
      2*Real.exp (-(N:ℝ)*((1-2*ζ)*d/2)^2) ≤ η/2 := by
  let b := (1-2*ζ)*d
  have hb : 0 < b := mul_pos (by linarith [hz.2]) hd
  have hb' : b ≤ 1 := by
    unfold b;linarith [mul_le_of_le_one_right (show 0 ≤ 1-2*ζ by linarith [hz.2]) hu,hz.1]
  let N := comparisons b η
  have hi : 0 < Real.log (1/η) := Real.log_pos ((lt_div_iff₀ he).mpr (by linarith))
  have hlow : 72*Real.log (1/η) ≤ (N:ℝ)*b^2 :=
    (div_le_iff₀ (sq_pos_of_pos hb)).mp (Nat.le_ceil _)
  refine ⟨N,pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hlow) (sq_nonneg _),?_,?_⟩
  · have h := (comparisons_bound hb hb' he he').1
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hd)]
    simpa only [b,N,mul_pow,mul_assoc] using h
  · have h : Real.exp (-(N:ℝ)*(b/2)^2) ≤ η^3 := by
      rw [← Real.exp_log (pow_pos he 3),Real.log_pow,Nat.cast_ofNat,Real.exp_le_exp]
      rw [one_div,Real.log_inv] at hlow hi
      linarith
    have h2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ he.le hl 2) he.le
    change 2*Real.exp (-(N:ℝ)*(b/2)^2) ≤ η/2
    linarith

omit [Fintype G] in
theorem finite_fast (s : Finset Q) (d : Q → ℝ) (hd : ∀ q ∈ s, 0 < d q) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ ∈ Ico (0:ℝ) (1/2), ∀ η : ℝ, 0 < η →
      η ≤ Real.exp (-1) → η ≤ 1/2 → ∃ n : ℕ,
      (n:ℝ)*(1-2*ζ)^2 ≤ C*Real.log (1/η) ∧ ∀ (M : ℕ) (B : ℝ), 0 ≤ B →
        ∀ P : Premise Q K,
          (∀ z : Policy Q, guarantees (fun π i x => P π i x ∧
            ∀ q ∈ s, dist (z q) (π q) < d q) ζ M B) →
          guarantees P ζ (M+n) (B+η) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,one_pos,?_⟩
    intro ζ hz η he he' hl
    refine ⟨0,?_,?_⟩
    · simpa using Real.log_nonneg (show 1 ≤ 1/η from
        (le_div_iff₀ he).mpr (by linarith))
    intro M B hB P h
    obtain ⟨g,hg,hg'⟩ := h (fun _ => ⟨0,le_rfl,zero_le_one⟩)
    exact ⟨g,hg,fun π i x hp => (hg' π i x ⟨hp,by simp⟩).trans
      (le_add_of_nonneg_right he.le)⟩
  | @insert a s hn ih =>
    obtain ⟨C,hC,ih⟩ := ih (fun q h => hd q (Finset.mem_insert_of_mem h))
    have ha : 0 < min (d a) 1 := lt_min (hd _ (Finset.mem_insert_self _ _)) one_pos
    refine ⟨2*C+73/(min (d a) 1)^2,by positivity,?_⟩
    intro ζ hz η he he' hl
    obtain ⟨n,hn',hm⟩ := ih ζ hz (η/2) (half_pos he) (by linarith) (by linarith)
    obtain ⟨N,hN,hcost,herr⟩ := fast_cost ha (min_le_right _ _) hz he he' hl
    refine ⟨n+N,?_,?_⟩
    · rw [Nat.cast_add]
      linarith only [hn',hcost,mul_le_mul_of_nonneg_left (split_log he hl) hC.le]
    intro M B hB P h
    have hs (u : Coin) :
        guarantees (fun π i x => P π i x ∧ dist u (π a) < min (d a) 1) ζ
          (M+n) (B+η/2) := by
      apply hm _ _ hB
      intro z
      obtain ⟨g,hg,hg'⟩ := h (Function.update z a u)
      refine ⟨g,hg,?_⟩
      rintro π i x ⟨⟨hx,hu⟩,hπ⟩
      refine hg' π i x ⟨hx,?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simpa using (lt_min_iff.mp hu).1
      · have hqa : q ≠ a := fun h => hn (h ▸ hq)
        simpa [Function.update_of_ne hqa] using hπ q hq
    obtain ⟨g,hg,hg'⟩ := fast_test a P hz ha (min_le_right _ _) (by positivity) hs N hN
    rw [←Nat.add_assoc]
    exact ⟨g,hg,fun π i x hp => (hg' π i x hp).trans (by linarith)⟩

#print axioms finite_fast

end
end MAIS.O2.Radius
