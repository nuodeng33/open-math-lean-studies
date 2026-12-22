module

public import ShiftProfiles.Potential

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module

def target (g β : ℝ) (y : ℕ) := g*β^y

variable {g β δ : ℝ} {m r a l J B D u v y h : ℕ}

lemma geometric_mean (b : 1 ≤ β) (sum : 2*y ≤ u+v) :
    2*β^y ≤ β^u+β^v := by
  have p : 0 < β := by linarith only [b]
  have le := pow_le_pow_right₀ b sum
  rw [pow_add,mul_comm 2 y,pow_mul] at le
  nlinarith only [le,sq_nonneg (β^u-β^v),pow_pos p u,pow_pos p v,pow_pos p y]

lemma geometric_join (b : 1 ≤ β) (pg : 0 ≤ g) (e : 0 ≤ δ) (pe : δ ≤ 1)
    (margin : (1+δ)*β^(l+1) ≤ 2*(1-δ)) (big : 2*l < y)
    (theta : (h:ℝ) ≤ δ*(r+1)) (small : (h:ℝ) ≤ δ*target g β y)
    (sum : 2*(y-l) ≤ u+v+2) :
    target g β y ≤ target g β u + (1-(h:ℝ)/(r+1))*target g β v - h := by
  have p : 0 < β := by linarith only [b]
  have mean := geometric_mean b (show 2*(y-(l+1)) ≤ u+v by omega)
  have hm := mul_le_mul_of_nonneg_right margin (show 0 ≤ g*β^(y-(l+1)) by positivity)
  have ha := mul_le_mul_of_nonneg_left mean (show 0 ≤ (1-δ)*g from
    mul_nonneg (sub_nonneg.mpr pe) pg)
  have fact : (1+δ)*target g β y ≤ (1-δ)*(target g β u + target g β v) := by
    unfold target
    rw [show β^y = β^(l+1)*β^(y-(l+1)) by
      rw [←pow_add,Nat.add_sub_of_le (by omega : l+1 ≤ y)]]
    linarith only [hm,ha]
  have le : (h:ℝ)/(r+1) ≤ δ := (div_le_iff₀ (by positivity)).mpr theta
  have hv := mul_le_mul_of_nonneg_right le (show 0 ≤ target g β v by unfold target; positivity)
  have hu := mul_nonneg e (show 0 ≤ target g β u by unfold target; positivity)
  linarith only [fact,small,hv,hu]

lemma target_mono (b : 1 ≤ β) (pg : 0 ≤ g) : Monotone (target g β) :=
  fun _ _ le => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b le) pg

theorem geometric_targets {d : ℝ}
    (b : 1 ≤ β) (pg : 0 ≤ g) (e : 0 ≤ δ) (pe : δ < 1)
    (margin : (1+δ)*β^(l+1) ≤ 2*(1-δ))
    (pay : D*(m+2+B) ≤ B*B) (pos : 0 < B) (length : 0 < l)
    (room : (2:ℝ)*B < d) (start : target g β (2*l) ≤ a)
    (great : 1 ≤ δ*D) (top : target g β J ≤ (δ*(r+1))*D) :
    Targets m r a l J B D d (target g β) := by
  have pd : 0 < (D:ℝ) := by
    by_contra! bad
    linarith only [mul_nonpos_of_nonneg_of_nonpos e bad,great]
  refine ⟨pay,pos,length,room,fun _ le => (target_mono b pg le).trans start,?_⟩
  intro y yj big
  let h := ⌊target g β y/D⌋₊
  have nonneg : 0 ≤ target g β y := by
    have p : 0 < β := by linarith only [b]
    unfold target; positivity
  have floor : (h:ℝ) ≤ target g β y/D := Nat.floor_le (by positivity)
  have theta : (h:ℝ) ≤ δ*(r+1) :=
    floor.trans ((div_le_iff₀ pd).mpr ((target_mono b pg yj).trans top))
  have small : (h:ℝ) ≤ δ*target g β y := by
    apply floor.trans
    apply (div_le_iff₀ pd).mpr
    linarith only [mul_le_mul_of_nonneg_right great nonneg]
  have le : (h:ℝ) < (r:ℝ)+1 := theta.trans_lt (by
    simpa using mul_lt_mul_of_pos_right pe (show 0 < (r:ℝ)+1 by positivity))
  have fits : target g β y ≤ (D:ℝ)*((h:ℝ)+1) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ pd).mp (Nat.lt_floor_add_one (target g β y/D))).le
  have hl : h < r+1 := by exact_mod_cast le
  exact ⟨h,by omega,fits,fun _ _ sum => geometric_join b pg e pe.le margin big theta small sum⟩

end
end MultiplicationBudget.ShiftProfiles
