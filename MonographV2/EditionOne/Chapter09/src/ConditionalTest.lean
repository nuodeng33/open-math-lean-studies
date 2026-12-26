module
public import HitFibers
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset
open scoped Classical
variable {n m : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
noncomputable section
/-- Keep a test failure on the full sample only when at least m hits occurred. -/
def manyBad (H : Finset Ω) (m : ℕ) (B : Finset (Fin n → Ω)) :=
  B.filter fun X => m≤(hitMask H X).card
/-- Aggregate all hit-indicator masks without paying a factor for the number
of masks. The chosen conditional bad test is on m exactly uniform H-samples. -/
theorem manyBad_count (H : Finset Ω) (B : Finset (Fin n → Ω)) (E : Finset (Fin m→H))
    (c : ℝ) (hc0 : 0≤c) (hc : (E.card:ℝ) ≤ c * H.card^m)
    (h : ∀ I (hI : m≤I.card) (X : maskFiber H I), X.val ∈ B →
      (firstHitsEquiv I hI H X).1 ∈ E) :
    ((manyBad H m B).card:ℝ) ≤ c*(Fintype.card Ω)^n := by
  classical
  let F:=manyBad H m B
  have fiber (I: Finset (Fin n)) : ((F.filter (fun X=>hitMask H X=I)).card:ℝ) ≤ c*(maskFiber H I).card := by
    by_cases hI : m≤I.card
    · let Q:=maskFiber H I
      let U:=Q.attach.filter fun X=>X.val∈F
      have hh : (U.card:ℝ) ≤ c*Fintype.card Q := by
        apply product_fiber_bound (firstHitsEquiv I hI H) U E
        · simpa using hc
        · intro X hX; exact h I hI X (mem_filter.mp (mem_filter.mp hX).2).1
      have e : Q.filter (fun X=>X∈F)=F.filter (fun X=>hitMask H X=I) := by
        ext X; simp [Q,maskFiber,and_comm]
      dsimp only [U] at hh
      rw [filter_attach (fun X=>X∈F) Q,card_map,card_attach,e,Fintype.card_coe] at hh
      exact hh
    · have he : F.filter (fun X=>hitMask H X=I)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr;intro X hX
        have hx:=(mem_filter.mp hX).1
        have hz := (mem_filter.mp hx).2
        change m≤(hitMask H X).card at hz
        rw [(mem_filter.mp hX).2] at hz
        exact hI hz
      simp only [he,card_empty,Nat.cast_zero]
      exact mul_nonneg hc0 (Nat.cast_nonneg _)
  have e1 := card_eq_sum_card_fiberwise (s:=F) (t:=univ) (f:=hitMask H) (fun _ _=>mem_univ _)
  have e2 := card_eq_sum_card_fiberwise (s:=(univ:Finset (Fin n→Ω))) (t:=univ)
    (f:=hitMask H) (fun _ _=>mem_univ _)
  have ce : ∑ I:Finset (Fin n),((maskFiber H I).card:ℝ)=(Fintype.card Ω:ℝ)^n := by
    exact_mod_cast (show ∑I:Finset (Fin n),(maskFiber H I).card=(Fintype.card Ω)^n by
      simpa [maskFiber] using e2.symm)
  change (F.card:ℝ) ≤ _
  rw [e1,Nat.cast_sum,←ce,mul_sum]
  exact sum_le_sum fun I _=>fiber I

theorem fullTest_count (H : Finset Ω) (B : Finset (Fin n → Ω)) (E : Finset (Fin m→H))
    (c : ℝ) (hc0 : 0≤c) (hc : (E.card:ℝ) ≤ c * H.card^m)
    (hΩ : 0<Fintype.card Ω) (hμ : 2*(m:ℝ) ≤ n*((H.card:ℝ)/Fintype.card Ω))
    (h : ∀ I (hI : m≤I.card) (X : maskFiber H I), X.val ∈ B →
      (firstHitsEquiv I hI H X).1 ∈ E) :
    (B.card:ℝ)/(Fintype.card Ω:ℝ)^n ≤ c+Real.exp (-(m:ℝ)/4) := by
  have e : B⊆(manyBad H m B) ∪ fewHits H n m := by
    intro X hX;by_cases hI:m≤(hitMask H X).card
    · exact mem_union_left _ (mem_filter.mpr ⟨hX,hI⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hI⟩)
  have he := (card_le_card e).trans (card_union_le _ _)
  have he' : (B.card:ℝ)≤(manyBad H m B).card+((fewHits H n m).card:ℝ) := by exact_mod_cast he
  have hp := pow_pos (Nat.cast_pos.mpr hΩ : (0:ℝ)<Fintype.card Ω) n
  apply (div_le_iff₀ hp).mpr
  have h1:=manyBad_count H B E c hc0 hc h
  have h2:=(div_le_iff₀ hp).mp (few_hits_chernoff H hΩ hμ)
  linarith
end
end StructureCompetition.Angular.WeightedCube
