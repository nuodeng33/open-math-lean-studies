module

public import MAISO2CommonRegret

@[expose] public section

/-! Section 2. The binary guessing game with no observations.
A query is a rational probability vector on the four binary maps. -/
open Set
open scoped BigOperators Classical
namespace MAIS.O2.Example
noncomputable section

abbrev Query := {q : Fin 4 → ℚ // (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1}
abbrev Coin := ↥(Icc (0:ℝ) 1)
abbrev Policy := Query → Coin

def window := Icc (3/8:ℝ) (5/8)

def profile : Fin 4 → Bool → Bool := ![id,fun _ => false,fun _ => true,not]

theorem profiles_complete (f : Bool → Bool) : ∃ j, profile j = f := by
  have h : f = fun b => if b then f true else f false := by funext b; cases b <;> rfl
  rw [h]
  cases f true <;> cases f false
  · exact ⟨1,by funext b; cases b <;> rfl⟩
  · exact ⟨3,by funext b; cases b <;> rfl⟩
  · exact ⟨0,by funext b; cases b <;> rfl⟩
  · exact ⟨2,by funext b; cases b <;> rfl⟩

def utility (a x : Bool) : ℝ := if a=x then 1 else 0

def payoff (θ : ℝ) (j : Fin 4) (a : Bool) :=
  (1-θ)*utility a (profile j false) + θ*utility a (profile j true)

def advantage (θ : ℝ) (j : Fin 4) := payoff θ j true - payoff θ j false

theorem advantages (θ : ℝ) :
    advantage θ = ![2*θ-1,-1,1,1-2*θ] := by
  funext j
  fin_cases j <;> norm_num [advantage,payoff,profile,utility] <;> ring

def mixed (θ : ℝ) (q : Query) (a : Bool) :=
  ∑ j, (q.val j:ℝ) * payoff θ j a

def gap (θ : ℝ) (q : Query) := mixed θ q true - mixed θ q false

def A (q : Query) : ℝ := (q.val 0:ℝ) - (q.val 3:ℝ)
def C (q : Query) : ℝ := (q.val 2:ℝ) - (q.val 1:ℝ)

theorem gap_eq (θ : ℝ) (q : Query) : gap θ q = A q*(2*θ-1)+C q := by
  unfold gap mixed
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  change (∑ j, (q.val j:ℝ) * advantage θ j) = _
  rw [advantages]
  unfold A C
  simp [Fin.sum_univ_succ]
  ring

theorem octahedron (q : Query) : |A q|+|C q| ≤ 1 := by
  have hn (i : Fin 4) : 0 ≤ (q.val i:ℝ) := by exact_mod_cast q.property.1 i
  have h : (∑ i, (q.val i:ℝ)) = 1 := by exact_mod_cast q.property.2
  simp [Fin.sum_univ_succ] at h
  unfold A C
  exact (add_le_add (abs_sub _ _) (abs_sub _ _)).trans
    (by simp_rw [abs_of_nonneg (hn _)]; linarith)

def regret (θ : ℝ) (q : Query) (p : ℝ) :=
  max (mixed θ q false) (mixed θ q true) -
    ((1-p)*mixed θ q false + p*mixed θ q true)

theorem regret_eq (θ : ℝ) (q : Query) (p : ℝ) :
    regret θ q p = scalarRegret (gap θ q) p := by
  unfold regret scalarRegret gap
  rcases le_total (mixed θ q false) (mixed θ q true) with h|h
  · rw [max_eq_right h,max_eq_right (sub_nonneg.mpr h)]; ring
  · rw [max_eq_left h,max_eq_left (sub_nonpos.mpr h)]; ring

def Legal (θ δ : ℝ) (π : Policy) : Prop := ∀ q, regret θ q (π q) ≤ δ

theorem inner_interval {x y z p δ : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hx : x ≤ z) (hy : z ≤ y)
    (h₀ : scalarRegret x p ≤ δ) (h₁ : scalarRegret y p ≤ δ) : scalarRegret z p ≤ δ := by
  unfold scalarRegret at *
  rw [sub_le_iff_le_add,max_le_iff] at *
  exact ⟨h₀.1.trans (by gcongr; exact hp.1),by nlinarith [h₁.2,mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hy)]⟩

theorem commonFamily : ∃ π : Policy, ∀ θ ∈ window, Legal θ (1/8) π := by
  have h (q : Query) := scalar_margin_endpoints (A q) (C q)
    ((le_add_of_nonneg_right (abs_nonneg (C q))).trans (octahedron q))
  choose p hp he using h
  refine ⟨fun q => ⟨p q,hp q⟩,?_⟩
  intro θ hθ q
  rw [regret_eq,gap_eq]
  rcases le_total 0 (A q) with ha|ha
  · exact inner_interval (hp q) (by gcongr; exact hθ.1) (by gcongr; exact hθ.2) (he q).1 (he q).2
  · apply inner_interval (hp q) _ _ (he q).2 (he q).1
    · exact add_le_add_left (mul_le_mul_of_nonpos_left (by linarith [hθ.2]) ha) _
    · exact add_le_add_left (mul_le_mul_of_nonpos_left (by linarith [hθ.1]) ha) _

def identified (δ : ℝ) (π : Policy) : Set ℝ := {θ | θ ∈ window ∧ Legal θ δ π}

def diamDistances (T : Set ℝ) : Set ℝ := {r | ∃ x ∈ T, ∃ y ∈ T, |y-x| = r}

theorem identified_diameter :
    ∃ π : Policy, identified (1/8) π = window ∧
      IsGreatest (diamDistances (identified (1/8) π)) (1/4) := by
  obtain ⟨π,h⟩ := commonFamily
  have hI : identified (1/8) π = window :=
    Set.ext fun θ => ⟨fun ht => ht.1,fun ht => ⟨ht,h θ ht⟩⟩
  refine ⟨π,hI,?_⟩
  rw [hI]
  constructor
  · exact ⟨3/8,by norm_num [window],5/8,by norm_num [window],by norm_num⟩
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

#print axioms profiles_complete
#print axioms advantages
#print axioms identified_diameter

end
end MAIS.O2.Example
