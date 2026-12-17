module

public import MAISDecayProfile

@[expose] public section
/-! Action-level probability identities. All counts are counting measure,
and the two-transitive shortcut is confined to the point action. -/
namespace MAIS.CosetSelection
noncomputable section
open MAIS.Decay
open scoped Classical
variable {X : Type} [MulAction S5 X] [Fintype X] {x : X} {q u : ℝ} {f : S5 → ℝ}

theorem channel_total (f : S5 → ℝ) (x : X) : ∑ y, channel f x y = 1 := by
  unfold channel
  rw [Finset.sum_comm]
  simp [prior_total]

theorem action_count (h : ∀ y : X, ∃ s : S5, s • x = y) (hq : q * Fintype.card X = 1) :
    countAction X q := by
  have hh (y z : X) : ∃ s : S5, s • y = z := by
    obtain ⟨a,rfl⟩ := h y
    obtain ⟨b,rfl⟩ := h z
    exact ⟨b*a⁻¹,by simp [mul_smul]⟩
  intro y z
  let g (w : X) := freq (fun s => s • y = w)
  have he (w : X) : g w = g z := by
    obtain ⟨s,hs⟩ := hh w z
    apply Fintype.sum_equiv (Equiv.mulLeft s)
    intro a
    change (if a • y = w then (1:ℝ) else 0) = if (s*a) • y = z then 1 else 0
    rw [mul_smul, ← hs, (MulAction.injective s).eq_iff]
  have ht : ∑ w, g w = 120 := by
    unfold g freq
    rw [Finset.sum_comm]
    simp [order_s5]
  rw [Finset.sum_congr rfl (fun w (_ : w ∈ Finset.univ) => he w)] at ht
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  change g z = _
  calc
    _ = (q * Fintype.card X) * g z := by rw [hq, one_mul]
    _ = _ := by rw [mul_assoc,ht,mul_comm]

omit [Fintype X] in
theorem constant_profile (hcount : countAction X q)
    (hc : channel f x x = 1-u) (hl : q*u < q*u/(1-q))
    (ho : ∀ y, y ≠ x → channel f x y = q*u/(1-q))
    (hi : ∀ y, y ≠ x → q*u < channel f y x) : Profile x f q u := by
  refine ⟨hcount,hc,fun y hy => hl.trans_eq (ho y hy).symm,hi,fun z t ht => ?_⟩
  rw [← hcount x z]
  unfold freq
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a • x = z
  · have he : a⁻¹ • t ≠ x := fun h => ht ((inv_smul_eq_iff.mp h).trans ha)
    simp [ha,ho _ he]
  · simp [ha]

theorem count_points : countAction (Fin 5) (1/5) :=
  action_count (x:=(0:Fin 5)) (fun y => ⟨Equiv.swap _ y,Equiv.swap_apply_left _ _⟩) (by norm_num)

theorem profile_point {x : Fin 5} (hc : channel f x x = 1-u)
    (ho : ∀ y, y ≠ x → 1/5*u < channel f x y)
    (hi : ∀ y, y ≠ x → 1/5*u < channel f y x) : Profile x f (1/5) u := by
  refine ⟨count_points,hc,ho,hi,fun z t ht => ?_⟩
  let F (y : Fin 5) := ∑ a : S5, if a • x = z then channel f x (a⁻¹ • y) else 0
  have htot : ∑ y, F y = 120*(1/5) := by
    unfold F
    rw [Finset.sum_comm, ← count_points x z]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : a • x = z
    · simp only [if_pos h]
      exact (Fintype.sum_equiv (MulAction.toPerm a⁻¹) _ (channel f x) (fun _ => rfl)).trans
        (channel_total f x)
    · simp only [if_neg h,Finset.sum_const_zero]
  have hdiag : F z = 120*(1/5)*(1-u) := by
    rw [← count_points x z]
    unfold F freq
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a • x = z
    · have hh : a⁻¹ • z = x := inv_smul_eq_iff.mpr h.symm
      simp [h,hh,hc]
    · simp only [if_neg h,zero_mul]
  have hconst (y : Fin 5) (hy : y ≠ z) : F y = F t := by
    let s : S5 := Equiv.swap y t
    have hs : s • z = z := Equiv.swap_apply_of_ne_of_ne hy.symm ht.symm
    have ht' : s • y = t := Equiv.swap_apply_left _ _
    apply Fintype.sum_equiv (Equiv.mulLeft s)
    intro a
    change (if a • x = z then channel f x (a⁻¹ • y) else 0) =
      if (s*a) • x = z then channel f x ((s*a)⁻¹ • t) else 0
    have hh : (s*a) • x = z ↔ a • x = z := by
      rw [mul_smul, ← hs, (MulAction.injective s).eq_iff,hs]
    simp only [hh,mul_inv_rev,show ((a⁻¹*s⁻¹) • t) = a⁻¹ • y by rw [mul_smul,← ht',inv_smul_smul]]
  have hsum (y) : F y = F t + if z = y then F z - F t else 0 := by
    by_cases h : z = y
    · subst y; simp
    · simp [h,hconst y (Ne.symm h)]
  have hh := Finset.sum_congr rfl (fun y (_ : y ∈ Finset.univ) => hsum y)
  rw [htot,Finset.sum_add_distrib] at hh
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    Finset.sum_ite_eq, Finset.mem_univ,if_true,hdiag] at hh
  apply Eq.trans (b:=F t)
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a • x = z <;> simp only [ha,if_true,if_false]
  norm_num at hh ⊢
  linarith only [hh]

#print axioms action_count
#print axioms constant_profile
#print axioms profile_point
end
end MAIS.CosetSelection
