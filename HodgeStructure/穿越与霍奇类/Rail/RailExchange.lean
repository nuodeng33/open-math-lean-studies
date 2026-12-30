import RailRank
import RailCount

namespace QuiverTransport
open Module Finset
noncomputable section

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable [FiniteDimensional K V] [FiniteDimensional K W]

variable {n j k : ℕ} {f : Submodule K V → ℕ} {g : Submodule K W → ℕ}
  {A : V →ₗ[K] W} {U : Submodule K V} {Z : Submodule K W}

/-- Only this dimension inequality is needed to descend the arrow. -/
def Exchange (A : V →ₗ[K] W) (f : Submodule K V → ℕ) (g : Submodule K W → ℕ) :=
  ∀ U Z, f U + g Z ≤ f (U ⊓ Z.comap A) + g (Z ⊔ U.map A)

theorem line_exchange (h : Exchange A f g) (hn : k ≤ j) :
    line n f width j U + line n g width k Z ≤
      line n f width j (U ⊓ Z.comap A) + line n g width k (Z ⊔ U.map A) := by
  let X := U ⊓ Z.comap A
  let Y := Z ⊔ U.map A
  have hv : (f U : ℤ) + g Z ≤ (f X : ℤ) + g Y := by exact_mod_cast h U Z
  have hr : (width X : ℤ) + width Y = (width U : ℤ) + width Z := by
    exact_mod_cast exchange_rank U A Z
  have ht : (width X : ℤ) ≤ width U := by
    exact_mod_cast (Submodule.finrank_mono (show X ≤ U from inf_le_left))
  have hj : (k : ℤ) ≤ j := by exact_mod_cast hn
  change _ ≤ line n f width j X + line n g width k Y
  unfold line
  linarith only [mul_le_mul_of_nonneg_left hv (show (0 : ℤ) ≤ n.factorial by positivity),
    congrArg (fun a => (k : ℤ) * a) hr,
    mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr ht)]

theorem descend_arrow (h : Exchange A f g) (hV : finrank K V ≤ n) (hn : k ≤ j)
    (hu : Wins n f width j U) (hz : Wins n g width k Z) : U.map A ≤ Z := by
  let X := U ⊓ Z.comap A
  let Y := Z ⊔ U.map A
  have he : mid n f width j X = mid n f width j U := by
    have h₀ := line_exchange (n := n) (U := U) (Z := Z) h hn
    have h₁ := line_exchange (n := n) (U := U) (Z := Z) h (show k+1 ≤ j+1 from Nat.succ_le_succ hn)
    have h₂ := hu X
    have h₃ := hz Y
    unfold mid at h₂ h₃ ⊢
    unfold X Y at *
    omega
  have hd := (ends (fun v => v.finrank_le.trans hV) hu X).2.2 he
  have hx : X = U := strict_width inf_le_left hd.symm
  exact Submodule.map_le_iff_le_comap.mpr (inf_eq_left.mp hx)

end
end QuiverTransport
