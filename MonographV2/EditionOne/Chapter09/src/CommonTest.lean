module
public import ConditionalTest
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset Set Real
open scoped Classical
variable {s r n : ℕ}
noncomputable section
/-- Convex hull of actual sample rows at *exactly* the declared radius, not the ball. -/
def hitHull (r : ℕ) (A : Fin n → Finset (Fin s)) : Set (Fin s → ℝ) :=
  convexHull ℝ (shellVector '' (Set.range A ∩ (shell s r: Set (Finset (Fin s)))))
def failedHits (s r n : ℕ) : Finset (Fin n→Finset (Fin s)) :=
  Finset.univ.filter fun A=>(fun _ : Fin s => (r:ℝ)/s) ∉ hitHull r A
def sampleBudget (s r : ℕ) : ℕ :=
  ⌈2*((shellJ (shellDelta s r)*s:ℕ):ℝ)*(2:ℝ)^s/(s.choose r:ℝ)⌉₊

theorem hits_fail_probability {s r : ℕ} (hr : 0<r) (hrs : 2*r≤s) :
    let m:=shellJ (shellDelta s r)*s
    let n:=sampleBudget s r
    ((failedHits s r n).card:ℝ) / ((2:ℝ)^s)^n ≤ exp (-10*s)+exp (-(m:ℝ)/4) := by
  let m:=shellJ (shellDelta s r)*s
  let n:=sampleBudget s r
  let H:=shell s r
  let Ω:=Finset (Fin s)
  have hc : H.card=s.choose r := by simp [H,shell,card_powersetCard]
  have hCard : Fintype.card Ω=2^s := by simp [Ω]
  have hb : 0<(s.choose r:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hmu : 2*(m:ℝ) ≤ (n:ℝ)*(H.card/(Fintype.card Ω:ℝ)) := by
    rw [hc,hCard,Nat.cast_pow,Nat.cast_ofNat]
    have hn := Nat.le_ceil (2*(m:ℝ)*(2:ℝ)^s/(s.choose r:ℝ))
    change _≤(n:ℝ) at hn
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) s)).mpr
    exact (div_le_iff₀ hb).mp hn
  have h6 := (simultaneous_shell_bound hr hrs).1.trans_lt (simultaneous_shell_bound hr hrs).2
  have hE : ((failedSamples s r m).card:ℝ) ≤ exp (-10*s)*H.card^m :=
    (div_le_iff₀ (pow_pos (by simpa only [hc] using hb) m)).mp h6.le
  have e := fullTest_count H (failedHits s r n) (failedSamples s r m)
    (exp (-10*s)) (exp_pos _).le hE (by rw [hCard];positivity) hmu
  change ((failedHits s r n).card:ℝ)/((2:ℝ)^s)^n ≤ _
  rw [hCard,Nat.cast_pow,Nat.cast_ofNat] at e
  apply e
  intro I hI X hx
  apply mem_filter.mpr ⟨mem_univ _,?_⟩
  have hbad : (fun _ : Fin s => (r:ℝ)/s) ∉ hitHull r X.val := (mem_filter.mp hx).2
  intro hi; apply hbad
  apply convexHull_mono (𝕜:=ℝ) ?_ hi
  rintro _ ⟨j,rfl⟩
  let t:=(firstHitsEquiv I hI H X).1 j
  refine ⟨t.val,⟨⟨(pickSlots I hI (.inl j)).val,(selectedHit_is_sample I hI H X j).symm⟩,t.property⟩,rfl⟩

theorem strict_union_budget {s r : ℕ} (hr : 0<r) (hrs : 2*r≤s) :
    let m:=shellJ (shellDelta s r)*s
    (2:ℝ)^s*(exp (-10*s)+exp (-(m:ℝ)/4))<1 := by
  let δ:=shellDelta s r
  let J:=shellJ δ
  have hs : 0<s := by omega
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hδ : 0<δ := by dsimp [δ,shellDelta];positivity
  have hd : δ≤1/64 := by
    dsimp [δ,shellDelta];apply (div_le_iff₀ (by positivity)).mpr
    have h:(2:ℝ)*r≤s := by exact_mod_cast hrs
    linarith
  have hA : (80:ℝ)≤8/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hL : (1:ℝ)/2 ≤ log (8/δ) := by
    have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at ht
    have h:=log_le_log (show (0:ℝ)<2 by norm_num) (show 2≤8/δ by linarith)
    linarith
  have hJ : (40:ℝ)≤J := calc
    _ ≤ 8/δ*log (8/δ) := by nlinarith [mul_le_mul_of_nonneg_left hL (show 0≤8/δ by linarith)]
    _ ≤ _ := Nat.le_ceil _
  have hM : exp (-((J*s:ℕ):ℝ)/4) ≤ exp (-10*(s:ℝ)) := by
    rw [exp_le_exp,Nat.cast_mul];nlinarith only [mul_le_mul_of_nonneg_right hJ hs'.le]
  have ht : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hf := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) ht s
  rw [←exp_natCast_mul,mul_one] at hf
  change (2:ℝ)^s*(exp (-10*(s:ℝ))+exp (-((J*s:ℕ):ℝ)/4))<1
  calc
    _ ≤ exp (s:ℝ)*(exp 1*exp (-10*s)) := by
      apply mul_le_mul hf _ (add_nonneg (exp_pos _).le (exp_pos _).le) (exp_pos _).le
      nlinarith only [hM,mul_le_mul_of_nonneg_right ht (exp_pos (-10*(s:ℝ))).le]
    _ < _ := by
      conv_rhs => rw [←Real.exp_zero]
      rw [←exp_add,←exp_add,exp_lt_exp]
      have hh : (1:ℝ)≤s := by exact_mod_cast hs
      linarith
end
end StructureCompetition.Angular.WeightedCube
