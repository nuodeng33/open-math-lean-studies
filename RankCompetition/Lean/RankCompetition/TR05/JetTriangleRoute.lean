module

public import RankCompetition.TR05.JetTrianglePack
public import RankCompetition.TR05.JetTriangleShort
public import RankCompetition.TR05.JetTwinPlain

/-!
Convert the numerical pattern into a list of circuits for the original three modes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle

variable {a b c h r q s x y u v m t z w k : ℕ}
open Duo
variable (D : Sizes a b c q r x y s)
include D

theorem Sizes.both (hq : 3 ≤ q) (hz : x+y+2=c+z) (g : ℕ → ℕ → ℕ → ℕ)
    (h₁ : 4*s ≤ w*c) (h₂ : 3*s ≤ h*c) (ht : Rule x y q s z g w h) : Allocated a b c r := by
  let f := turn D.pos
  let W (i : Fin c) := g (bit r (f.symm i)) (bit r i) (bit r (f i))
  apply D.pack hq W (fun i => ht.bounded _ _ _ (small _) (small _) (small _))
  intro i
  obtain ⟨h₃,h₄⟩ := D.digits h₁ h₂ i
  obtain ⟨_,ha,hb⟩ := ht.rows _ _ _ _ (small _) (small _) (small _) (small _) h₃ h₄
  have hs : W (f i) = g (bit r i) (bit r (f i)) (bit r (f (f i))) :=
    by unfold W;rw [Equiv.symm_apply_apply]
  change r+((q+bit r (f i)-1)^2+1)+(W i)^2 ≤ _ ∧ _
  constructor
  · rw [hs]
    exact D.pay hz (small _) (small _) hb
  right
  change _ + (q+bit r (f i)) + (q+bit r (f (f i))) ≤ W (f i)+a
  rw [hs,D.first]
  change W i + bit r (f i) + bit r (f (f i)) ≤ _ at ha
  change _ ≤ g (bit r i) (bit r (f i)) (bit r (f (f i)))+x at ha
  omega

theorem Sizes.steady {e f : ℕ} (hz : x+y+2=c+z) (he : e ≤ 1) (hf : f ≤ 1)
    (hw : e+f ≤ x) (hb : Steady x y q s z e f) :
    Twin.Check.lane a b r (q+e) (q+f) = true := by
  have hi := D.large
  have hh : 2*q-1+1=2*q := by omega
  have hv : 2*q+x+y-2+2=2*q+x+y := by omega
  have ht := congrArg (fun t => t*q) hz
  simp only [Twin.Check.lane,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rw [D.first]; omega
  have hm : q+f ≤ r := by
    have h := (Nat.mul_le_mul_left q D.pos).trans D.lo
    omega
  suffices r + (q+e-1)^2 ≤ (a-(q+f))*(b-(q+f))+(q+f) by omega
  have hj : q-1+1=q := by omega
  unfold Steady at hb
  rw [D.first,D.second,D.sum]
  rcases (show e=0 ∨ e=1 by omega) with rfl | rfl <;>
    rcases (show f=0 ∨ f=1 by omega) with rfl | rfl <;>
    simp only [add_zero,zero_mul,one_mul,Nat.add_sub_cancel] at * <;>
    try rw [show 2*q+x-(q+1)=q-1+x by omega,show 2*q+y-(q+1)=q-1+y by omega]
  all_goals try rw [show 2*q+x-q=q+x by omega,show 2*q+y-q=q+y by omega]
  all_goals
    have hx := congrArg (fun w => w*x) hj
    have hy := congrArg (fun w => w*y) hj
    have hw' := congrArg (fun w => w*w) hj
    nlinarith only [hb,ht,hh,hv,hj,hx,hy,hw']

theorem Sizes.route (hq : 3 ≤ q) (hz : x+y+2=c+z) (hp : Pattern c x y q s z) :
    Twin.Check.plain a b c r = true ∨ Allocated a b c r := by
  rcases hp with h|⟨g,w,h,hw,hh,ht⟩
  case two => exact Or.inr (D.both hq hz g hw hh ht)
  left
  have aux (e f : ℕ) (he : e ≤ 1) (hf : f ≤ 1) (h₁ : s=0 → e+f=0)
      (h₂ : 2*s ≤ c → e+f ≤ 1) : Twin.Check.lane a b r (q+e) (q+f) = true :=
    D.steady hz he hf (h e f he hf h₁ h₂).1 (h e f he hf h₁ h₂).2
  have hc := D.pos
  have hr : c<r := by have := (Nat.mul_le_mul_right c hq).trans D.lo;omega
  have hq' : r/c=q := le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0<c)).mpr D.hi))
    ((Nat.le_div_iff_mul_le (by omega : 0<c)).mpr D.lo)
  have hs' : r%c=s := by
    have h₀ := Nat.mod_add_div r c
    rw [hq'] at h₀
    have := D.sum
    omega
  simp only [Twin.Check.plain,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    hq',hs']
  refine ⟨⟨⟨by omega,hr⟩,aux 0 0 (by omega) (by omega) (by omega) (by omega)⟩,?_⟩
  by_cases hs : s=0
  · exact Or.inl hs
  right
  refine ⟨⟨aux 0 1 (by omega) (by omega) (by omega) (by omega),
    aux 1 0 (by omega) (by omega) (by omega) (by omega)⟩,?_⟩
  by_cases hx : 2*s ≤ c
  · exact Or.inl hx
  exact Or.inr (aux 1 1 (by omega) (by omega) (by omega) (by omega))

end RankCompetition.TR05.Jet.Triangle
