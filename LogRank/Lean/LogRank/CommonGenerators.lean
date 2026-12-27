module

public import LogRank.PivotSquare
public import LogRank.DiluteCriterion

/-!
A growth estimate in every compatible quotient bounds the length
of a common list of generators, not just the rank of each individual
experiment. A common list conversely controls all pulled-back quotients.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Dilute
variable {X Y : Type} [Fintype X] [Fintype Y] {V C : Space X} {a b K : ℕ}

omit [Fintype X] in
theorem fills_zero (hc : C ≤ V) : Fills ⊥ V C ↔ Generates C V := by
  rw [Fills,level,bot_sup_eq,Generates]
  exact ⟨fun h => le_antisymm (prod_le hc le_rfl) h,fun h => h.ge⟩

theorem common (V : Space X) :
    ∃ C ≤ V, Generates C V ∧
      (∀ T ≤ V, Generates T V → dim C ≤ dim T) ∧
      2*dim (C*C) = dim C * dim C + dim C ∧
      dim C * dim C + dim C ≤ 2*dim (V*V) := by
  obtain ⟨C,hc,hh⟩ := free_generators ⊥ V
  have hd := hc.size
  simp only [inc,bot_sup_eq,dim_bot,Nat.sub_zero] at hd hh
  exact ⟨C,hc.1,(fills_zero hc.1).mp hc.2.1,
    fun T ht hg => hc.2.2 T ht ((fills_zero ht).mpr hg),hh,hd⟩

theorem Generates.bound (h : Generates C V) (hc : C ≤ V) : Bound V 1 (dim C) := by
  intro D E hv i S
  have he : inc E (C*(V^(i+1)*S)) ≤ dim C * inc D (V^(i+1)*S) := by
    obtain ⟨T,ht,hd⟩ := difference (le_sup_left : D ≤ D ⊔ V^(i+1)*S)
    have hx : E ⊔ C * (V^(i+1)*S) ≤ E ⊔ C*T := by
      apply sup_le le_sup_left
      apply (prod_le le_rfl (le_sup_right.trans ht.ge)).trans
      rw [Submodule.mul_sup]
      exact sup_le_sup ((prod_le hc le_rfl).trans hv) le_rfl
    have hx' := (ProductGrowth.mono hx).trans ((dim_sup _ _).trans
      (Nat.add_le_add_left (dim_mul _ _) _))
    have hh : inc D (V^(i+1)*S) = dim T := by unfold inc; omega
    rw [hh]
    exact Nat.sub_le_iff_le_add'.mpr hx'
  rw [← h.powers S i,← mul_assoc,← pow_succ',h.powers,h.powers] at he
  rw [one_mul]
  exact he

omit [Fintype Y] in
theorem universal_of_generators (f : X → Y → Bool) (hc : C ≤ columns f)
    (he : Generates C (columns f)) (hd : a * dim C ≤ b) :
    Universal f a b := by
  intro I i l
  apply ((he.restrict l).bound (pull_le hc)).weaken (by decide)
  rw [Nat.mul_one]
  exact (Nat.mul_le_mul_left _ (dim_pull l C)).trans hd

theorem bound_minimal (h : Bound V a b) (ha : 0 < a) (hK : b ≤ K*a) : Minimal V V K := by
  intro W hw
  have ht := h.weaken (c := 1) ha (by rwa [one_mul]) W (V*W) le_rfl 0 1
  simp only [Nat.zero_add,pow_two,pow_one,mul_one,one_mul,inc,
    sup_eq_right.mpr (prod_le (le_refl V) hw),sup_eq_right.mpr hw] at ht
  have hi := Nat.mul_le_mul_left K (ProductGrowth.mono hw)
  rw [Nat.mul_sub] at ht
  omega

theorem dim_cutoff (V : Space X) : dim (V*V) < 2^(2*height (dim V)) := by
  have h := lt_two_height (dim V)
  rw [Nat.mul_comm 2,pow_mul,pow_two]
  exact (dim_mul _ _).trans_lt (Nat.mul_self_lt_mul_self h)

theorem common_of_bound (h : Bound V a b) (ha : 0 < a) (hk : 0 < K)
    (hb : b ≤ K*a) : ∃ C ≤ V, Generates C V ∧ dim C ≤ K*(2*height (dim V)) := by
  have hm := bound_minimal h ha hb
  have hx : missing V V ⊥ < 2^(2*height (dim V)) :=
    (Nat.sub_le _ _).trans_lt (dim_cutoff V)
  obtain ⟨C,_,hc,hs,he⟩ := hm.fill bot_le hk hx
  rw [dim_bot,zero_add] at hs
  exact ⟨C,hc,he,hs⟩

end LogRank.Paired
