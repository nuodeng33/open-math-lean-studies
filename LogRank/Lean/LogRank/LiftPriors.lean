module

public import LogRank.ChargeRigidity

/-! Lift priors through arbitrary local maps. Full support is
retained by reserving half of each lifted law for the uniform law. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a : I → ℝ} {c : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

def mean (p g : X → ℝ) := avg (fun x => p x * g x)

theorem mean_one (hp : Law p) : mean p (fun _ => 1) = 1 := by
  simp [mean,avg,hp.total]

omit [Nonempty X] in
theorem mean_nonneg (hp : Law p) {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ mean p g :=
  _root_.div_nonneg (sum_nonneg fun i _ => mul_nonneg (hp.pos i) (hg i)) (by positivity)

omit [Nonempty X] in
theorem mean_scale (p g : X → ℝ) (t : ℝ) :
    mean p (fun x => t * g x) = t * mean p g := by
  rw [mean,mean,avg,avg,← mul_div_assoc,mul_sum]
  exact congrArg (fun z : ℝ => z / Fintype.card X)
    (sum_congr rfl fun _ _ => by ring)

omit [Nonempty X] in
theorem mean_mono (hp : Law p) {g h : X → ℝ} (he : ∀ x, g x ≤ h x) :
    mean p g ≤ mean p h :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (he i) (hp.pos i)) (by positivity)

structure Lifted (l : I → X) (a : I → ℝ) (p : X → ℝ) : Prop where
  small : Law a
  source : ∀ i, 0 < a i
  full : Law p
  target : ∀ x, 0 < p x
  control : ∀ g : X → ℝ, (∀ x, 0 ≤ g x) → mean a (g ∘ l) ≤ 2*mean p g

theorem lift_law (l : I → X) (ha : Law a) (hs : ∀ i, 0 < a i) :
    ∃ p, Lifted l a p := by
  classical
  let N := (Fintype.card X:ℝ)
  let M := (Fintype.card I:ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hm : 0 < M := by unfold M; positivity
  let P (x : X) := ∑ i, if l i = x then a i else 0
  have he (g : X → ℝ) : ∑ x, P x*g x = ∑ i, a i*g (l i) := by
    simp only [P,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  have ht : ∑ x, P x = M := by simpa [ha.total] using he (fun _ => 1)
  let p (x : X) := (1 + (N/M)*P x)/2
  have hp (x : X) : 0 < p x := by
    have h₀ : 0 ≤ P x := sum_nonneg fun i _ => by split; exact ha.pos _; exact le_rfl
    unfold p
    positivity
  refine ⟨p,ha,hs,⟨fun i => (hp i).le,?_⟩,hp,fun g hg => ?_⟩
  · change (∑ x, p x) = N
    simp only [p,← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum,
      ht,div_mul_cancel₀ _ hm.ne']
    change (N+N)/2=N
    ring
  have hx : ∑ x, p x * g x =
      ((∑ x, g x) + (N/M) * ∑ i, a i*g (l i))/2 := by
    rw [← he]
    simp only [p,div_mul_eq_mul_div,add_mul,one_mul,mul_assoc,← sum_div,sum_add_distrib,
      ← mul_sum]
  rw [mean,mean,avg,avg,hx]
  change (∑ i, a i*g (l i))/M ≤ 2*(_/N)
  field_simp
  nlinarith only [mul_nonneg hm.le (sum_nonneg (s := univ) (fun i _ => hg i))]

end LogRank.Signal
