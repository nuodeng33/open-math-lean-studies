module

public import MAISDecayPairings

@[expose] public section

/-! The full strict threshold gaps for all four score laws. The direct
uniform score bound suffices; exact variances are unnecessary. -/
namespace MAIS.CosetSelection
open MAIS.Decay
noncomputable section
open scoped Classical

variable {ι : Type*} [Fintype ι] {x : Weights ι S5} {t b ε : ℝ}

private theorem support_norm {z : ℂ} {a M : ℝ} (h : z = (a : ℂ)) (ha : M ≤ 20*a) :
    M ≤ 20*‖z‖ := by
  rw [h,Complex.norm_real,Real.norm_eq_abs]
  exact ha.trans (mul_le_mul_of_nonneg_left (le_abs_self a) (by norm_num))

private theorem point_bound (I : Finset (Fin 5)) (ht : 0 < t) (s : S5) :
    -(t*I.card) ≤ pointScore I t s ∧ pointScore I t s ≤ t*I.card := by
  have hh : (fixedCount I s : ℝ) ≤ I.card := by
    exact_mod_cast Finset.card_filter_le I (fun i => s i = i)
  have h0 : (0:ℝ) ≤ fixedCount I s := by positivity
  have h1 : (0:ℝ) ≤ I.card := by positivity
  unfold pointScore
  rw [← mul_neg]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) ht.le,
    mul_le_mul_of_nonneg_left (by linarith) ht.le⟩

theorem support_five (hx : realizes x (pointScore Finset.univ t)) (ht : 0 < t)
    (hε : 0 < ε) (he : ε ≤ 1/20) :
    StrictSupport ε (parts {standard}) x := by
  refine strict_by_pairing hx ?_ (M:=6*t) ?_ ?_ ?_ ?_ hε he
  · simp [pointScore,fixedCount]
    linarith
  · intro s
    have h := point_bound Finset.univ ht s
    simp at h
    rw [abs_lt]
    constructor <;> linarith
  · rintro _ rfl
    exact Or.inl rfl
  · rintro _ rfl
    apply support_norm (a:=t)
    · rw [point_pairing _ _ residual_irreducible.1]
      norm_num
    · linarith
  · intro c hc hn
    have hh : standard ≠ c := Ne.symm hn
    rw [point_pairing _ _ hc]
    simp [hh]

theorem support_four (hx : realizes x (fun s => pointScore firstFour t s + parityScore b s))
    (ht : 0 < t) (hb : t < b) (hu : b < 3*t) (hε : 0 < ε) (he : ε ≤ 1/20) :
    StrictSupport ε (parts {standard,signs}) x := by
  have h4 : firstFour.card = 4 := by decide
  obtain ⟨_,_,_,hs,_,_⟩ := distinct
  refine strict_by_pairing hx ?_ (M:=6*t) ?_ ?_ ?_ ?_ hε he
  · simp [pointScore,fixedCount,h4,parityScore]
    linarith
  · intro s
    have h := point_bound firstFour ht s
    rw [h4] at h
    push_cast at h
    unfold parityScore
    rw [abs_lt]
    split_ifs <;> constructor <;> linarith
  · rintro _ (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rintro _ (rfl|rfl)
    · apply support_norm (a:=4*t/5)
      · rw [pairing_add,point_pairing _ _ residual_irreducible.1,parity_pairing _ residual_irreducible.1]
        simp [hs.symm,h4]
        ring
      · linarith
    · apply support_norm (a:=b/2)
      · rw [pairing_add,point_pairing _ _ (show signs ∈ irreducibles S5 from sgn_ok.simple),parity_pairing _ (show signs ∈ irreducibles S5 from sgn_ok.simple)]
        simp [hs]
      · linarith
  · intro c hc hn
    have h1 : standard ≠ c := fun h => hn (Or.inl h.symm)
    have h2 : signs ≠ c := fun h => hn (Or.inr h.symm)
    rw [pairing_add,point_pairing _ _ hc,parity_pairing _ hc]
    simp [h1,h2]

def tiltedSupport (p : Bool) : Set (S5 → ℂ) :=
  {c | c = standard ∨ c = signs ∨ p ∧ c = pairResidual}

theorem support_tilt (p : Bool) (hx : realizes x (tiltScore p))
    (hε : 0 < ε) (he : ε ≤ 1/20) :
    StrictSupport ε (parts (tiltedSupport p)) x := by
  let b := Real.log 49
  let t := Real.log (boost p)
  have ht : 0 < t := Real.log_pos (by cases p <;> norm_num [boost])
  have hb : t < b := Real.log_lt_log (by cases p <;> norm_num [boost]) (by cases p <;> norm_num [boost])
  have hu : b < 2*t := by
    have hh := Real.log_lt_log (by norm_num : (0:ℝ)<49)
      (by cases p <;> norm_num [boost] : (49:ℝ)<(boost p:ℝ)^2)
    rw [Real.log_pow] at hh
    simpa [t,b] using hh
  obtain ⟨_,_,_,hs,hp,hq⟩ := distinct
  have hden : 2*t ≤ 20*(t/idx p) := by
    cases p <;> norm_num [idx] <;> linarith
  refine strict_by_pairing hx ?_ (M:=2*t) ?_ ?_ ?_ ?_ hε he
  · have hm : marked p 1 := by cases p <;> decide
    simp only [tiltScore,hm,if_true,parityScore,even_one]
    change 0 < t*(1-1/idx p)+b*(1-1/2)
    rcases p with _|_ <;> norm_num [idx] <;> linarith
  · intro s
    change |t*((if marked p s then 1 else 0)-1/idx p)+b*((if even s then 1 else 0)-1/2)| < 2*t
    rw [abs_lt]
    rcases p with _|_ <;> norm_num [idx] <;> split_ifs <;> constructor <;> linarith
  · rintro _ (rfl|rfl|⟨_,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro _ (rfl|rfl|⟨hp',rfl⟩)
    · apply support_norm (a:=t/idx p) _ hden
      rw [tilt_pairing _ residual_irreducible.1]
      simp [hp.symm,hs.symm,t,div_eq_mul_inv]
    · apply support_norm (a:=b/2)
      · rw [tilt_pairing _ (show signs ∈ irreducibles S5 from sgn_ok.simple)]
        simp [hs,hq.symm,b]
      · linarith
    · apply support_norm (a:=t/idx p) _ hden
      rw [tilt_pairing _ residual_irreducible.2]
      simp [hp,hq,hp',t,div_eq_mul_inv]
  · intro c hc hn
    have h1 : standard ≠ c := fun h => hn (Or.inl h.symm)
    have h2 : signs ≠ c := fun h => hn (Or.inr (Or.inl h.symm))
    have h3 : ¬(p ∧ pairResidual = c) := fun h => hn (Or.inr (Or.inr ⟨h.1,h.2.symm⟩))
    rw [tilt_pairing _ hc]
    simp [h1,h2,h3]

#print axioms support_five
#print axioms support_four
#print axioms support_tilt
end
end MAIS.CosetSelection
