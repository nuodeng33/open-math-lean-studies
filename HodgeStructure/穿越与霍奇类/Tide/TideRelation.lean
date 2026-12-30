import TideLinear

namespace ShortLevel
open Finset
noncomputable section
variable {n : ℕ} [NeZero n]

def relation (p c : ℕ) (u v w : Vec n) :=
  lap (u-w) + wm p ((c:ℚ) • (u-w)+(v-w)) = 0

def length (u v w : Vec n) := size u+size v+size w

def limit (p c : ℕ) : ℚ := ((c:ℚ)+1)*((p:ℚ)^2+2*p)

def integral (x : Vec n) : Prop := ∀ i, whole (x i)

def probe (p c : ℕ) (u v w : Vec n) : Prop :=
  ∃ x : Vec n, atom x ∧ u=weight p x ∧ v= -pressure p c x ∧ w=0

theorem center (p c : ℕ) (hp : 3 ≤ (p:ℚ)) (u v w : Vec n) (he : relation p c u v w) :
    ∃ x, u-w=weight p x ∧ v-w= -pressure p c x := by
  obtain ⟨x,hx⟩ := (wm_bij hp).surjective (u-w)
  refine ⟨x,hx.symm,?_⟩
  unfold relation at he
  rw [←hx,lap_act,←map_add] at he
  have hm := (wm_bij hp).injective (he.trans (map_zero (wm p)).symm)
  rw [wm_act,←add_assoc] at hm
  exact eq_neg_of_add_eq_zero_right hm

omit [NeZero n] in
theorem integral_sub {x y : Vec n} (hx : integral x) (hy : integral y) : integral (x-y) :=
  fun j => whole_sub (hx j) (hy j)

omit [NeZero n] in
theorem recover_lap {x : Vec n} (p c : ℕ) (hx : integral (weight p x))
    (hy : integral (-pressure p c x)) : integral (lap x) := by
  intro i
  have ha := whole_sub (whole_sub whole_nul (hy i)) (whole_mul c (hx i))
  simpa only [pressure,Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    zero_sub,neg_neg,add_sub_cancel_right] using ha

omit [NeZero n] in
theorem diffs {p c : ℕ} {u v w x : Vec n}
    (hu : u-w=weight p x) (hv : v-w= -pressure p c x) :
    u-v = pressure p ((c:ℚ)+1) x := by
  rw [←sub_sub_sub_cancel_right u v w,hu,hv,pressure,pressure,add_smul,one_smul]
  abel

theorem cost_win {p c : ℕ} {u v w x : Vec n}
    (hu : u-w=weight p x) (hv : v-w= -pressure p c x) :
    size (pressure p ((c:ℚ)+1) x) ≤ size u + size v := by
  rw [←diffs hu hv]
  exact size_sub u v

omit [NeZero n] in
theorem plain (p c : ℕ) (x : Vec n) :
    relation p c (weight p x) (-pressure p c x) 0 := by
  unfold relation
  rw [sub_zero,sub_zero,←wm_act,lap_act,←map_add]
  rw [pressure,←wm_act,←add_assoc,add_neg_cancel,map_zero]

end
end ShortLevel
