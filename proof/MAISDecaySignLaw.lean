module

public import GroupDecayPalomarNumerals

public import MAISDecayPointLaws

@[expose] public section
/-! The sign detector at all three parity tilts. -/
namespace MAIS.CosetSelection
noncomputable section
open MAIS.Decay
open scoped Classical
variable {f : S5 → ℝ} {r u : ℝ}

local instance signAction : MulAction S5 ℤˣ where
  smul s t := Equiv.Perm.sign s * t
  one_smul t := by change Equiv.Perm.sign (1:S5) * t = t; simp
  mul_smul s t u := by
    change Equiv.Perm.sign (s*t)*u = Equiv.Perm.sign s*(Equiv.Perm.sign t*u)
    rw [map_mul,mul_assoc]


theorem profile_sign (hu : 0 < u) (h : (∑ s, if even s then prior f s else 0) = 1-u) :
    Profile (1:ℤˣ) f (1/2) u := by
  have hh (y : ℤˣ) (hy : y ≠ 1) : channel f 1 y = u ∧ channel f y 1 = u := by
    have he : y = -1 := (Int.units_eq_one_or y).resolve_left hy
    subst y
    have H : (∑ s, if ¬even s then prior f s else 0) = u := by
      have he (s) : (if ¬even s then prior f s else 0) =
          prior f s - (if even s then prior f s else 0) := by split_ifs <;> simp
      simp only [he,Finset.sum_sub_distrib,h,prior_total]
      ring
    rw [← H]
    constructor <;> refine Finset.sum_congr rfl fun s _ => ?_
    · have he (y : ℤˣ) : s • y = Equiv.Perm.sign s * y := rfl
      obtain h'|h' := Int.units_eq_one_or (Equiv.Perm.sign s) <;> simp [he,even,h']
    · have he (y : ℤˣ) : s • y = Equiv.Perm.sign s * y := rfl
      obtain h'|h' := Int.units_eq_one_or (Equiv.Perm.sign s) <;> simp [he,even,h']
  apply constant_profile
  · apply action_count (x:=(1:ℤˣ))
    · intro y
      obtain ⟨s,he⟩ := MAIS.CosetSelection.sign_surjective y
      exact ⟨s,show Equiv.Perm.sign s * 1 = y by rw [he,mul_one]⟩
    · norm_num [Fintype.card_units_int]
  · rw [← h]
    refine Finset.sum_congr rfl fun s _ => ?_
    have he (y : ℤˣ) : s • y = Equiv.Perm.sign s * y := rfl
    simp [he,even]
  · norm_num;linarith
  · intro y hy
    rw [(hh y hy).1]
    ring
  · intro y hy
    rw [(hh y hy).2]
    linarith

theorem tests_sign {k : ℝ} (i : ParityTiles) (hk : 0 < k) (hu : 0 < u)
    (h : (∑ s, if even s then prior f s else 0) = 1-u)
    (hr : (1/2)^2*Real.sqrt (2/(1/2*(1-1/2)))*u = 240*r) :
    (parityGrid k i).Tests f r u := by
  have he : acted (1:ℤˣ) k (1/2) i = parityGrid k i := by
    have h1 : (fun s : S5 => s • (1:ℤˣ)) = Equiv.Perm.sign := by
      funext s; exact mul_one _
    have h2 : (fun s : S5 => s⁻¹ • (1:ℤˣ)) = fun s => (Equiv.Perm.sign s)⁻¹ := by
      funext s
      change Equiv.Perm.sign s⁻¹ * (1:ℤˣ) = _
      rw [mul_one,map_inv]
    unfold acted parityGrid
    rw [h1,h2]
    rfl
  rw [← he]
  exact (profile_sign hu h).tests (he.symm ▸ parity_good hk i) hu hr

theorem four_even :
    (∑ s, if even s then prior rowTwoScore s else 0) = 1-2*κ₁ := by
  have h := four_parity_balance.2.2.1
  unfold evenWeight at h
  rw [permutations_eq_univ] at h
  calc
    _ = ((∑ s, if even s then fourParityWeight s else 0 : ℕ):ℝ) / 84938 := by
      rw [Nat.cast_sum,Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases he : even s <;> simp [he,four_law]
    _ = _ := by rw [h]; norm_num [κ₁]

def rowRate (κ : ℝ) :=
  letI : (120 : ℕ).AtLeastTwo := groupPalomarNat120
  letI : (2 : ℕ).AtLeastTwo := groupPalomarNat2
  κ/(120*Real.sqrt 2)
def κ₂ : ℝ := 1/100

theorem rate_algebra (κ : ℝ) :
    (1/2)^2*Real.sqrt (2/(1/2*(1-1/2)))*(2*κ) = 240*rowRate κ ∧
    (1/5)^2*Real.sqrt (2/(1/5*(1-1/5)))*(10*κ) = 240*rowRate κ ∧
    (1/10)^2*Real.sqrt (2/(1/10*(1-1/10)))*(30*κ) = 240*rowRate κ := by
  have H (x a : ℝ) (ha : 0 ≤ a) (hx : x = (a*Real.sqrt 2)^2) :
      Real.sqrt x = a*Real.sqrt 2 := hx ▸ Real.sqrt_sq (by positivity)
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have h (a x : ℝ) (ha : 0 ≤ a) (hx : x = a^2*2) :
      Real.sqrt x = a*Real.sqrt 2 := H _ _ ha (by rw [mul_pow,h2,hx])
  rw [h 2 (2/(1/2*(1-1/2))) (by norm_num) (by norm_num),
    h (5/2) (2/(1/5*(1-1/5))) (by norm_num) (by norm_num),
    h (10/3) (2/(1/10*(1-1/10))) (by norm_num) (by norm_num)]
  unfold rowRate
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> rw [h2] <;> ring

#print axioms tests_sign
#print axioms four_even
#print axioms rate_algebra
end
end MAIS.CosetSelection
