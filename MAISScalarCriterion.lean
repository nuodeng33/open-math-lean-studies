module

public import MAISScalarAssignment
public import MAISScalarSupport

@[expose] public section

/-! A finite optimization over sign subsets proves existence and necessity
without assuming that a minimizing dictionary has a particular shape. -/
open Set MeasureTheory
open scoped BigOperators Classical
namespace MAIS.AlignmentFrontier.Tied.Recovery
noncomputable section
variable {m d : ℕ} {w : Fin m → ℝ} {D : Fin d → ℝ} {s α ε : ℝ} {p : Set Bool}

def objective (w : Fin m → ℝ) (D : Fin d → ℝ) (s α : ℝ) :=
  ∫ x, optimum D α (hidden w x) ∂inputLaw m s
def Optimal (w : Fin m → ℝ) (D : Fin d → ℝ) (s α : ℝ) :=
  legal D ∧ ∀ A : Fin d → ℝ, legal A → objective w D s α ≤ objective w A s α
def Recovers (w : Fin m → ℝ) (d : ℕ) (s α ε : ℝ) :=
  ∀ D : Fin d → ℝ, Optimal w D s α → Matched w D ε
def actual (w : Fin m → ℝ) (D : Fin d → ℝ) (s α : ℝ) (σ : Bool) :=
  ∫ x, gain α (peak D σ) (sign σ*hidden w x) ∂inputLaw m s
def nominal (w : Fin m → ℝ) (p : Set Bool) (s α : ℝ) (σ : Bool) :=
  if σ ∈ p then G w s α σ else 0
def reward (w : Fin m → ℝ) (p : Set Bool) (s α : ℝ) :=
  (∫ x, (hidden w x)^2 ∂inputLaw m s) - nominal w p s α true - nominal w p s α false

theorem nonneg_G (w : Fin m → ℝ) (s α : ℝ) (σ : Bool) : 0 ≤ G w s α σ :=
  integral_nonneg (fun _ => by simp [gain,sq_nonneg])

theorem gain_int (hs : 0 < s) (hs' : s < 1) (w : Fin m → ℝ) (α M : ℝ) (σ : Bool) :
    Integrable (fun x => gain α M (sign σ * hidden w x)) (inputLaw m s) :=
  input_integrable hs.le hs'.le ((gain_cont α M).comp (continuous_const.mul (hidden_cont w)))

theorem objective_eq (hs : 0 < s) (hs' : s < 1) (ha : 0 < α)
    (w : Fin m → ℝ) (D : Fin d → ℝ) :
    objective w D s α = (∫ x, (hidden w x)^2 ∂inputLaw m s)
      - actual w D s α true - actual w D s α false := by
  have hp := gain_int hs hs' w α (peak D true) true
  have hn := gain_int hs hs' w α (peak D false) false
  have hh : Integrable (fun x => (hidden w x)^2) (inputLaw m s) :=
    input_integrable hs.le hs'.le ((hidden_cont w).pow 2)
  unfold objective actual
  rw [← integral_sub hh hp,← integral_sub (by exact hh.sub hp) hn]
  apply integral_congr_ae
  filter_upwards with x
  simpa only [sign,if_true,Bool.false_eq_true,if_false,one_mul,neg_one_mul,Pi.pow_apply] using
    (exact_code ha D (hidden w x)).1

theorem actual_le (hs : 0 < s) (hs' : s < 1) (ha : 0 < α) (w : Fin m → ℝ)
    (hd : legal D) (σ : Bool) : actual w D s α σ ≤ nominal w (signs D) s α σ := by
  unfold actual nominal
  split
  · rename_i h
    have hp : 0 < peak D σ := peak_pos.mpr h
    apply integral_mono (gain_int hs hs' _ _ _ _) (gain_int hs hs' _ _ _ _)
    intro x
    dsimp only
    rw [gain,gain,if_neg hp.ne',if_neg one_ne_zero]
    apply pow_le_pow_left₀ (le_max_left _ _) _ 2
    exact max_le_max le_rfl (sub_le_sub_left
      (div_le_div_of_nonneg_left ha.le (by positivity)
        (mul_le_mul_of_nonneg_left (peak_le hd σ) (by norm_num))) _)
  · rename_i h
    have hp := (peak_ge D σ).antisymm (not_lt.mp (mt peak_pos.mp h))
    simp [← hp,gain]

theorem reward_le (hs : 0 < s) (hs' : s < 1) (ha : 0 < α)
    (w : Fin m → ℝ) (hd : legal D) :
    reward w (signs D) s α ≤ objective w D s α := by
  rw [objective_eq hs hs' ha]
  exact sub_le_sub (sub_le_sub_left (actual_le hs hs' ha w hd true) _)
    (actual_le hs hs' ha w hd false)

theorem Canonical.exact (h : Canonical p D) (hs : 0 < s) (hs' : s < 1) (ha : 0 < α)
    (w : Fin m → ℝ) : objective w D s α = reward w p s α := by
  have he (σ : Bool) : actual w D s α σ = nominal w p s α σ := by
    unfold actual nominal
    split
    · rename_i h'
      rw [h.full σ h']
      rfl
    · rename_i h'
      have hn : σ ∉ signs D := h.same.symm ▸ h'
      have hp := (peak_ge D σ).antisymm (not_lt.mp (mt peak_pos.mp hn))
      simp [← hp,gain]
  rw [objective_eq hs hs' ha,he,he]
  rfl

theorem canon_subset {q p : Set Bool} (h : q ⊆ p) (hp : Fintype.card p ≤ d) :
    ∃ D : Fin d → ℝ, Canonical q D :=
  canonical_exists ((Fintype.card_le_of_embedding (Set.embeddingOfSubset q p h)).trans hp)

theorem active_dictionary (w : Fin m → ℝ) (d : ℕ)
    (hs : 0 < s) (hs' : s < 1) (ha : 0 < α) :
    ∃ D : Fin d → ℝ, Optimal w D s α ∧ Thin D ∧
      ∀ σ ∈ signs D, α/2 < height w σ := by
  let P := Finset.univ.filter (fun p : Set Bool => Fintype.card p ≤ d)
  have hp : P.Nonempty := ⟨signs (0 : Fin d → ℝ),Finset.mem_filter.mpr ⟨Finset.mem_univ _,signs_card _⟩⟩
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image P (fun p => reward w p s α) hp
  let q := {σ ∈ p | α/2 < height w σ}
  obtain ⟨D,hD⟩ := canon_subset (q := q) (p := p) (fun _ h => h.1) (Finset.mem_filter.mp hp).2
  have hq (σ : Bool) : nominal w q s α σ = nominal w p s α σ := by
    by_cases h : α/2 < height w σ
    · simp [nominal,q,h]
    · have hz := (nonneg_G w s α σ).antisymm (not_lt.mp (mt (G_pos hs hs').mp h))
      simp [nominal,q,h,← hz]
  refine ⟨D,⟨hD.ok,?_⟩,hD.thin,?_⟩
  · intro A hA
    rw [hD.exact hs hs' ha,show reward w q s α = reward w p s α by unfold reward; rw [hq,hq]]
    exact (hmin (signs A) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,signs_card A⟩)).trans
      (reward_le hs hs' ha w hA)
  · rw [hD.same]
    exact fun _ h => h.2

#print axioms active_dictionary

theorem scalar_criterion (w : Fin m → ℝ) (d : ℕ)
    (hs : 0 < s) (hs' : s < 1) (ha : 0 < α) (he : 0 ≤ ε) (he' : ε < 1) :
    Recovers w d s α ε ↔
      Thin w ∧ Fintype.card (signs w) ≤ d ∧ ∀ σ ∈ signs w, α/2 < height w σ := by
  constructor
  · intro h
    obtain ⟨A,hA,ht,hg⟩ := active_dictionary w d hs hs' ha
    obtain ⟨hsub,hthin⟩ := matched_signs he' (h A hA)
    have hc : Fintype.card (signs w) ≤ Fintype.card (signs A) :=
      Fintype.card_le_of_embedding (Set.embeddingOfSubset (signs w) (signs A) hsub)
    exact ⟨hthin ht,hc.trans (signs_card A),fun σ hσ => hg σ (hsub hσ)⟩
  · rintro ⟨ht,hcard,hstrict⟩ D hD
    obtain ⟨A,hA⟩ := canonical_exists hcard
    have hcomp := (reward_le hs hs' ha w hD.1).trans (hD.2 A hA.ok)
    rw [hA.exact hs hs' ha] at hcomp
    have hu (σ : Bool) : nominal w (signs D) s α σ ≤ nominal w (signs w) s α σ := by
      unfold nominal
      by_cases h : σ ∈ signs w
      · rw [if_pos h]
        split
        · exact le_rfl
        · exact nonneg_G _ _ _ _
      · have hh := not_lt.mp (mt height_pos.mp h)
        have hz : G w s α σ = 0 := le_antisymm
          (not_lt.mp (mt (G_pos hs hs').mp (by linarith))) (nonneg_G _ _ _ _)
        simp [hz]
    unfold reward at hcomp
    apply aligned he ht
    intro σ hσ
    by_contra hx
    have hl : nominal w (signs D) s α σ < nominal w (signs w) s α σ := by
      rw [nominal,nominal,if_neg hx,if_pos hσ]
      exact (G_pos hs hs').mpr (hstrict σ hσ)
    cases σ <;> linarith only [hcomp,hu true,hu false,hl]

#print axioms scalar_criterion

end
end MAIS.AlignmentFrontier.Tied.Recovery
