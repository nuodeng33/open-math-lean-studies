module
public import FourthKernel
public import ShellTail
public import InclusionLaw
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset
open scoped BigOperators
set_option linter.unusedSimpArgs false
private theorem positive_shell_depth {s r : ℕ} (hr : 0<r) (hrs : 2*r≤s)
    (a : Fin s → ℝ) (ha : ∑i,a i=0) (hne : ∃i, a i ≠ 0) :
    (r:ℝ)/(32*s) ≤ ((shell s r).filter (fun S => 0<shellValue a S)).card / ((shell s r).card:ℝ) := by
  classical
  let Ω:=shell s r
  let X:=shellValue a
  let p:=inclusionProb s r
  let A := ∑i,(a i)^2
  let F := ∑i,(a i)^4
  let m := 𝔼 S ∈ Ω, (X S)^2
  let q := 𝔼 S ∈ Ω, (X S)^4
  let N := (Ω.card:ℝ)
  let Z := ((Ω.filter (fun S => 0<X S)).card:ℝ)
  have hn : 0<N := by
    dsimp [N,Ω,shell]; rw [card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hAe : 0<A := by
    obtain ⟨i,hi⟩ := hne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi) (single_le_sum (f:=fun j=> (a j)^2)
      (fun j _ => sq_nonneg _) (mem_univ i))
  have hF : 0≤F := sum_nonneg (fun i _ => by positivity)
  have hFA : F≤A^2 := by
    have f := sum_sq_le_sq_sum_of_nonneg (s:=(@univ (Fin s) _)) (f:=fun i=>(a i)^2) (fun i _=>sq_nonneg _)
    simpa only [F,A,←pow_mul] using f
  have ppos (j : ℕ) : 0≤p j := by dsimp only [p,inclusionProb]; split_ifs <;> positivity
  have p1 := inclusion_one hr (show r≤s by omega)
  have hs : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  change p 1 = (r:ℝ)/s at p1
  have hp : 0<p 1 := by rw [show p 1=(r:ℝ)/s from p1]; positivity
  have h12 := inclusion_step_half hrs 1
  have h23 := inclusion_step_half hrs 2
  have h34 := inclusion_step_half hrs 3
  change 2*p 2 ≤ p 1 at h12
  change 2*p 3 ≤ p 2 at h23
  change 2*p 4 ≤ p 3 at h34
  have hm : p 1*A/2 ≤ m := by
    rw [show m=(p 1-p 2)*A from shellValue_second r a ha]
    nlinarith only [mul_le_mul_of_nonneg_right h12 hAe.le]
  have hq : q ≤ 2*p 1*A^2 := by
    rw [show q=(p 1-7*p 2+12*p 3-6*p 4)*F+3*(p 2-2*p 3+p 4)*A^2 from shellValue_fourth r a ha]
    have hc : p 1-7*p 2+12*p 3-6*p 4 ≤ p 1-p 2 := by linarith [ppos 4]
    have h1 := (mul_le_mul_of_nonneg_right hc hF).trans
      (mul_le_mul_of_nonneg_left hFA (show 0≤p 1-p 2 by linarith [ppos 2]))
    have h2 := mul_le_mul_of_nonneg_right (show p 2-2*p 3+p 4 ≤ p 2 by linarith [ppos 3]) (sq_nonneg A)
    nlinarith only [h1,h2,mul_le_mul_of_nonneg_right h12 (sq_nonneg A)]
  have hmean : ∑S ∈ Ω,X S=0 := by
    rw [←card_mul_expect,show (𝔼 S ∈ Ω, X S)=p 1*(∑i,a i) from shellValue_mean r a,ha,mul_zero,mul_zero]
  have tail := centered_fourth_tail Ω X hmean
  rw [← card_mul_expect,←card_mul_expect] at tail
  change (N*m)^2 ≤ 4*Z*(N*q) at tail
  have hz : 0≤Z := Nat.cast_nonneg _
  have hm' := pow_le_pow_left₀ (show 0≤p 1*A/2 by positivity) hm 2
  have htail : m^2*N ≤ 4*Z*q := by
    apply le_of_mul_le_mul_right (a:=N) _ hn
    nlinarith only [tail]
  have htail' := htail.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  have down := (mul_le_mul_of_nonneg_right hm' hn.le).trans htail'
  have hfinal : p 1*N ≤ 32*Z := by
    apply le_of_mul_le_mul_right (a:=p 1*A^2) _ (by positivity)
    nlinarith only [down]
  change (r:ℝ)/(32*s) ≤ Z/N
  rw [show (r:ℝ)/(32*s)=p 1/32 by rw [p1];ring]
  apply (le_div_iff₀ hn).mpr; linarith

/-- Original WEIGHTED-CUBE (5), both strict inequalities, in exact finite uniform
probability. No general-position assumption or independence between coordinates. -/
theorem shell_depth_both {s r : ℕ} (hr : 0<r) (hrs : 2*r≤s)
    (a : Fin s → ℝ) (ha : ∑i,a i=0) (hne : ∃i, a i ≠ 0) :
    (r:ℝ)/(32*s) ≤ ((shell s r).filter (fun S => 0<∑i∈S,a i)).card / ((shell s r).card:ℝ) ∧
    (r:ℝ)/(32*s) ≤ ((shell s r).filter (fun S => (∑i∈S,a i)<0)).card / ((shell s r).card:ℝ) := by
  constructor
  · simpa only [shellValue_eq] using positive_shell_depth hr hrs a ha hne
  · have hn' : ∃i, -a i ≠ 0 := by simpa using hne
    have ha' : ∑i, -a i=0 := by simp [ha]
    simpa only [shellValue_eq,sum_neg_distrib,neg_pos] using positive_shell_depth hr hrs (fun i=>-a i) ha' hn'
end StructureCompetition.Angular.WeightedCube
