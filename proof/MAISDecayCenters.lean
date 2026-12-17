module

public import GroupDecayPalomarNumerals

public import MAISDecayGrids

@[expose] public section

/-! Four concrete full-width balanced networks, not merely score laws.
Physical efficacy and spectral classification at their centers are
proved independently of dynamical attraction. -/
namespace MAIS.CosetSelection
open MAIS.Decay
noncomputable section
open scoped Classical

abbrev Row1 := FiveCells ⊕ Fin 3
abbrev Row2 := FourParityCells ⊕ Fin 24
abbrev Row3 := ((Fin 5 × Fin 5) ⊕ ParityTiles) ⊕ Fin 99
abbrev Row4 := ((TwoSet × TwoSet) ⊕ ParityTiles) ⊕ Fin 24

def cellsOne (t : ℝ) : Row1 → Cell :=
  letI : NeZero (4 + 1 : ℕ) := groupPalomarFinFive
  letI : (3 : ℕ).AtLeastTwo := groupPalomarNat3
  split (pointGrid (Function.Embedding.refl (Fin 5)) t) (0,0,0) 3
def cellsTwo : Row2 → Cell :=
  letI : NeZero (4 + 1 : ℕ) := groupPalomarFinFive
  letI : (2 : ℕ).AtLeastTwo := groupPalomarNat2
  letI : (24 : ℕ).AtLeastTwo := groupPalomarNat24
  letI : (568 : ℕ).AtLeastTwo := groupPalomarNat568
  letI : (81 : ℕ).AtLeastTwo := groupPalomarNat81
  split (Sum.elim (pointGrid firstFourEmbedding (Real.log 2))
    (parityGrid (Real.log (568/81)))) (.inl (0,0,0)) 24
def cellsThree : Row3 → Cell :=
  letI : NeZero (4 + 1 : ℕ) := groupPalomarFinFive
  letI : (36 : ℕ).AtLeastTwo := groupPalomarNat36
  letI : (5 : ℕ).AtLeastTwo := groupPalomarNat5
  letI : (49 : ℕ).AtLeastTwo := groupPalomarNat49
  letI : (99 : ℕ).AtLeastTwo := groupPalomarNat99
  split (Sum.elim (acted (0:Fin 5) (Real.log 36) (1/5)) (parityGrid (Real.log 49)))
    (.inl (0,0)) 99
def cellsFour : Row4 → Cell :=
  letI : (21 : ℕ).AtLeastTwo := groupPalomarNat21
  letI : (10 : ℕ).AtLeastTwo := groupPalomarNat10
  letI : (49 : ℕ).AtLeastTwo := groupPalomarNat49
  letI : (24 : ℕ).AtLeastTwo := groupPalomarNat24
  split (Sum.elim (acted pair01 (Real.log 21) (1/10)) (parityGrid (Real.log 49)))
    (.inl (pair01,pair01)) 24

def rowTwoScore (s : S5) :=
  pointScore firstFour (Real.log 2) s + parityScore (Real.log (568/81)) s

structure Circuit {J : Type} [Fintype J] (C : J → Cell)
    (f : S5 → ℝ) (S : Set (S5 → ℂ)) : Prop where
  width : Fintype.card J = 128
  good : ∀ j, (C j).Good
  scores : realizes (network C) f
  support : ∀ ε : ℝ, 0 < ε → ε ≤ 1/20 → StrictSupport ε (parts S) (network C)

theorem Circuit.live {J : Type} [Fintype J] {C : J → Cell}
    {f : S5 → ℝ} {S : Set (S5 → ℂ)} (h : Circuit C f S) (j : J) :
    (∃ a b, (C j).A a ∧ (C j).B b) ∧
    ∀ a b, (C j).A a → (C j).B b → 0 < (network C).1 j a + (network C).2.1 j b := by
  obtain ⟨a,ha⟩ := (h.good j).2.2.2.1
  obtain ⟨b,hb⟩ := (h.good j).2.2.2.2
  exact ⟨⟨a,b,ha,hb⟩,fun _ _ => (C j).active (h.good j)⟩

theorem circuit_one {t : ℝ} (ht : 0 < t) :
    Circuit (cellsOne t) (pointScore Finset.univ t) {standard} := by
  have hf : realizes (network (cellsOne t)) (pointScore Finset.univ t) := by
    apply split_realizes (point_good _ ht)
    intro a b c
    simpa using point_score (Function.Embedding.refl (Fin 5)) t a b c
  exact ⟨by norm_num [Row1],split_good (point_good _ ht) _ _,hf,
    fun _ hε he => support_five hf ht hε he⟩

theorem circuit_two : Circuit cellsTwo rowTwoScore {standard,signs} := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : Real.log 2 < Real.log (568/81) := Real.log_lt_log (by norm_num) (by norm_num)
  have hu : Real.log (568/81) < 3*Real.log 2 := by
    have hh := Real.log_lt_log (by norm_num : (0:ℝ)<568/81)
      (by norm_num : (568:ℝ)/81 < 2^3)
    rw [Real.log_pow] at hh
    simpa using hh
  have hg := sum_good (point_good firstFourEmbedding h2) (parity_good (h2.trans h))
  have hf : realizes (network cellsTwo) rowTwoScore := by
    apply split_realizes hg
    intro a b c
    rw [sum_score,point_score,parity_score,show Finset.univ.map firstFourEmbedding = firstFour by decide]
    rfl
  have hc : Fintype.card ℤˣ = 2 := by rfl
  exact ⟨by norm_num [Row2,hc],split_good hg _ _,hf,
    fun _ hε he => support_four hf h2 h hu hε he⟩

theorem circuit_three :
    Circuit cellsThree (tiltScore false) (tiltedSupport false) := by
  have ht (y : Fin 5) : ∃ a : S5, a • (0:Fin 5) = y := ⟨Equiv.swap 0 y,Equiv.swap_apply_left _ _⟩
  have hg := sum_good (acted_good ht (Real.log_pos (by norm_num : (1:ℝ) < 36))
    (q:=(1:ℝ)/5) (by norm_num) (by norm_num)) (parity_good (Real.log_pos (by norm_num : (1:ℝ)<49)))
  have hf : realizes (network cellsThree) (tiltScore false) := by
    apply split_realizes hg
    intro a b c
    rw [sum_score,acted_score,parity_score]
    have hh : marked false (error a b c) ↔ error a b c • (0:Fin 5) = 0 := by
      simp only [marked,Bool.false_eq_true,if_false]; rfl
    norm_num [tiltScore,boost,idx,hh]
  have hc : Fintype.card ℤˣ = 2 := by rfl
  exact ⟨by norm_num [Row3,hc],split_good hg _ _,hf,fun _ hε he => support_tilt _ hf hε he⟩

theorem circuit_four : Circuit cellsFour (tiltScore true) (tiltedSupport true) := by
  have ht (y : TwoSet) : ∃ a : S5, a • pair01 = y := by
    obtain ⟨s,_,hs⟩ := pair_trans y
    exact ⟨s,hs⟩
  have hg := sum_good (acted_good ht (Real.log_pos (by norm_num : (1:ℝ) < 21))
    (q:=(1:ℝ)/10) (by norm_num) (by norm_num)) (parity_good (Real.log_pos (by norm_num : (1:ℝ)<49)))
  have hf : realizes (network cellsFour) (tiltScore true) := by
    apply split_realizes hg
    intro a b c
    rw [sum_score,acted_score,parity_score]
    have hh := pair_mark (error a b c) (by rw [permutations_eq_univ]; exact Finset.mem_univ _)
    norm_num [tiltScore,boost,idx,hh]
  have hc : Fintype.card ℤˣ = 2 := by rfl
  exact ⟨by norm_num [Row4,hc,orbit_certificates.1],split_good hg _ _,hf,
    fun _ hε he => support_tilt _ hf hε he⟩

#print axioms circuit_one
#print axioms circuit_two
#print axioms circuit_three
#print axioms circuit_four
end
end MAIS.CosetSelection
