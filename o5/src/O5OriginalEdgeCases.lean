module

public import O5RankMClass

@[expose] public section

/-! The original trivial-group statement (§§2–4) and the arbitrary
prescribed positive cutoff along changing characteristic-two fields (§5.2). -/
open CategoryTheory Filter MeasureTheory MAIS.Decay MAIS.O5Regular
  MAIS.SelectionLaw MAIS.SelectionNonzeroLimit MAIS.SelectionRadial
open scoped MatrixGroups Topology

namespace MAIS.O5OriginalEdgeCases
noncomputable section

theorem trivial_catalog_empty {G : Type} [Group G] [Fintype G] [DecidableEq G]
    [Subsingleton G] : IsEmpty (Key G) := by
  refine ⟨fun k => ?_⟩
  obtain ⟨χ, hχ, _⟩ := Finset.mem_image.mp k.property
  obtain ⟨⟨V,hV,hC⟩,hne⟩ := (chars_iff G χ).mp hχ
  letI := hV
  exact MAIS.O5SL2.nontrivial_character_has_nontrivial_action V (hC ▸ hne)
    (fun g => by rw [Subsingleton.elim g 1, map_one])

/-- For any path, every time and every cutoff, the original detector
has no candidate class. This covers both activations and their time limits. -/
theorem trivial_group_law {G : Type} [Group G] [Fintype G] [DecidableEq G]
    [Subsingleton G] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ε : ℝ)
    (w : Ω → Key G → ℝ) : law μ ε w = Measure.dirac ∅ := by
  letI := trivial_catalog_empty (G:=G)
  have h : keySet ε w = fun _ => ∅ := by
    funext x
    ext k
    exact isEmptyElim k
  rw [law,h,Measure.map_const,measure_univ,one_smul]

theorem catalog_degree_charTwo {K : Type} [Field K] [Fintype K] [CharP K 2]
    [Fintype (SL(2,K))] [DecidableEq (SL(2,K))] (i : Species (SL(2,K))) :
    Fintype.card K - 1 ≤ dim (SL(2,K)) i.val := by
  obtain ⟨⟨V,hV,hC⟩,hne⟩ := (chars_iff _ _).mp i.property
  letI := hV
  rw [dim_correct _ i.property V hV hC]
  exact MAIS.O5SL2.trace_degree_SL2 V
    (MAIS.O5SL2.nontrivial_character_has_nontrivial_action V (hC ▸ hne))

theorem widthOne_charTwo_cutoff {K I : Type} [Field K] [Fintype K] [CharP K 2]
    [Fintype (SL(2,K))] [DecidableEq (SL(2,K))] [Fintype I] [Unique I]
    (ε : ℝ) (hε : Real.sqrt 2 / ((Fintype.card K - 1 : ℕ) : ℝ) < ε)
    (activation : Bool) (p : Params I (SL(2,K))) :
    {k : Key (SL(2,K)) | ε ≤ spectralWeight (labelOf (SL(2,K)))
      (Subtype.val : Species (SL(2,K)) → _)
      (physicalCentered activation p) k} = ∅ := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
  have hK : 1 < Fintype.card K := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hq : (0 : ℝ) < ((Fintype.card K - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt hK)
  obtain ⟨i, hi⟩ := label_surj k
  have hD : ((Fintype.card K - 1 : ℕ) : ℝ) ≤ (classDegree k : ℝ) := by
    rw [← degree_eq_classDegree hi]
    exact_mod_cast catalog_degree_charTwo i
  have hc : (k.val.card : ℝ) ≤ 2 := by
    have h := at_most_two_in_class k
    change (positions (labelOf (SL(2,K))) k).card ≤ 2 at h
    rw [label_positions_card] at h
    exact_mod_cast h
  have hs : Real.sqrt ((k.val.card : ℝ) * (Fintype.card I : ℝ)) ≤ Real.sqrt 2 := by
    apply Real.sqrt_le_sqrt
    simpa using hc
  have hd : (0 : ℝ) < (classDegree k : ℝ) := hq.trans_le hD
  have hb := (grouped_physical_rankM_bound p activation k).trans
    ((div_le_div_of_nonneg_right hs hd.le).trans
      (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hq hD))
  exact ⟨fun h => (not_le_of_gt (hb.trans_lt hε)) h, False.elim⟩

local instance primeTwoPalomar : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem exists_power_of_two_below_cutoff (ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ Real.sqrt 2 / (((2^n - 1 : ℕ) : ℝ)) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt 2 / ε)
  have hp : n + 1 < 2^(n+1) := Nat.lt_two_pow_self
  have hm : n < 2^(n+1) - 1 := by omega
  have hpos : (0 : ℝ) < (((2^(n+1) - 1 : ℕ) : ℝ)) := by exact_mod_cast (show 0 < 2^(n+1)-1 by omega)
  have hn' : (n : ℝ) < (((2^(n+1) - 1 : ℕ) : ℝ)) := by exact_mod_cast hm
  refine ⟨n+1, by omega, (div_lt_iff₀ hpos).mpr ?_⟩
  exact ((div_lt_iff₀ he).mp (hn.trans hn')).trans_eq (mul_comm _ _)

theorem prescribed_positive_cutoff_examples (ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧
      let K := GaloisField 2 n
      letI : Fintype (SL(2,K)) := Fintype.ofFinite _
      letI : DecidableEq (SL(2,K)) := Classical.decEq _
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (activation : Bool) (p : Ω → Params (Fin 1) (SL(2,K))),
        law μ ε (fun x => spectralWeight (labelOf (SL(2,K)))
          (Subtype.val : Species (SL(2,K)) → _)
          (physicalCentered activation (p x))) = Measure.dirac ∅ := by
  obtain ⟨n,hn,hcut⟩ := exists_power_of_two_below_cutoff ε he
  refine ⟨n,hn,?_⟩
  dsimp only
  let K := GaloisField 2 n
  letI : Fintype K := Fintype.ofFinite K
  letI : Fintype (SL(2,K)) := Fintype.ofFinite _
  letI : DecidableEq (SL(2,K)) := Classical.decEq _
  have hcard : Fintype.card K = 2^n := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 n hn.ne'
  intro Ω _ μ _ activation p
  have h (x : Ω) := widthOne_charTwo_cutoff ε (by rw [hcard]; exact hcut) activation (p x)
  have hfun : keySet ε (fun x => spectralWeight (labelOf (SL(2,K)))
      (Subtype.val : Species (SL(2,K)) → _)
      (physicalCentered activation (p x))) = fun _ => ∅ := funext h
  rw [law,hfun,Measure.map_const,measure_univ,one_smul]

#print axioms trivial_group_law
#print axioms catalog_degree_charTwo
#print axioms prescribed_positive_cutoff_examples
end
end MAIS.O5OriginalEdgeCases
