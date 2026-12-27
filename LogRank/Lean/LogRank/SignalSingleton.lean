module

public import LogRank.SignalTree

/-! A single public label and the tests computed by a deterministic
tree already give a scheme with zero steering information. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open LogRankConjecture LogRank.Positive SparsePhase Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {t : ℕ}

theorem yes_accurate (f : X → Y → Bool) (b : Bool) : Accurate f b (yes f b) := by
  have he : yes f b * (fun x y => error f b x y) = 0 := by
    funext x y
    simp only [Pi.mul_apply,Pi.zero_apply,yes,entry]
    split <;> norm_num
  have hm : mass (yes f b)+mass (error f b) = area X Y := by
    have hh x y : yes f b x y + error f b x y = 1 := by
      rw [yes,entry]
      split <;> norm_num
    unfold mass box
    simp only [← sum_add_distrib,hh]
    simp [area]
  have hp : 0 ≤ mass (yes f b) := mass_nonneg (fun x y => by unfold yes; split <;> norm_num)
  have hq : 0 ≤ mass (error f b) := mass_nonneg (fun x y => by rw [entry]; split <;> norm_num)
  have hr : mass (0 : X → Y → ℝ) = 0 := by simp [mass,box]
  unfold Accurate
  rw [he,hr]
  constructor <;> linarith only [hp,hq,hm]

def singleton (h : ∀ b, Cost (yes f b) ((2:ℝ)^t)) : Scheme X Y Unit t where
  prob := fun _ => 1
  left := fun _ _ => 1
  right := fun _ _ => 1
  accept := fun _ b => yes f b
  pos := fun _ => zero_le_one
  total := by simp
  prior := fun _ _ => by simp
  rows := fun _ => ⟨fun _ => zero_le_one,by simp⟩
  cols := fun _ => ⟨fun _ => zero_le_one,by simp⟩
  bounded := fun _ b x y => by unfold yes; split <;> simp
  cost := fun _ => h

theorem of_protocol (hf : Computes f t) : Admits f t := by
  obtain ⟨P,rfl,hp⟩ := hf
  have h b : Cost (yes P.eval b) ((2:ℝ)^t) :=
    (leaf_cost P b).mono (pow_le_pow_right₀ (by norm_num) hp)
  refine ⟨Unit,inferInstance,singleton h,?_,fun b => ?_⟩
  · simp [singleton,Scheme.information,div]
  have hh : (singleton h).action b = yes P.eval b := by
    funext x y
    simp [singleton,Scheme.action,pair]
  rw [hh]
  exact yes_accurate _ _

end LogRank.Signal
