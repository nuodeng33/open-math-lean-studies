import ParityValRoots
/-! B.4 as a first variation recurrence on the reduced common orbit.
We never take ratios of, or invert, eigenvalue differences. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open IsLocalRing Polynomial
variable {K F : Type} [Field K] [Field F] [Algebra F K]
  {z t G E α β d : K} {n : ℕ}


def hit (G E p q : K) (x : Vec K) := p*x.2.1/G+q*x.2.2/E

def tangent (z t G E : K) (p q : K) (y x : Vec K) : Vec K :=
  (z*y.1+t*y.2.1+t*hit G E p q x,
    y.2.1+G*y.1+p*x.1, y.2.2+q*x.1)

def jet (z t G E : K) (p q : ℕ → K) (x : Vec K) : ℕ → Vec K
  | 0 => 0
  | n+1 => tangent z t G E (p n) (q n) (jet z t G E p q x n) (turns z t G x n)

theorem turns_smul (z t G : K) (x : Vec K) (r : K) (n : ℕ) :
    turns z t G (r • x) n = r • turns z t G x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [turns,turns,ih]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [rot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem jet_smul (z t G E : K) (p q : ℕ → K) (x : Vec K) (r : K) (n : ℕ) :
    jet z t G E p q (r • x) n = r • jet z t G E p q x n := by
  induction n with
  | zero => simp [jet]
  | succ n ih =>
    rw [jet,jet,ih,turns_smul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [tangent,hit,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem turns_recurrence (h : Spec F z t G α β) (x : Vec K) (i : ℕ) :
    (turns z t G x (i+2)).1=(α+β)*(turns z t G x (i+1)).1 - α*β*(turns z t G x i).1 := by
  simp only [turns,rot]
  generalize turns z t G x i = u
  rw [h.sum]
  linear_combination u.1*h.prod

theorem jet_cov (h : Spec F z t G α β) (p q : ℕ → K) (x : Vec K) (i : ℕ) :
    let w := turns z t G x i
    cov β t (jet z t G E p q x (i+1))/t =
      β*(cov β t (jet z t G E p q x i)/t) + (β-1)*hit G E (p i) (q i) w + p i*w.1 := by
  dsimp only
  rw [jet]
  simp only [cov,tangent]
  have ht := h.t_ne
  field_simp
  linear_combination (jet z t G E p q x i).1*h.beta_root

#print axioms jet_smul
#print axioms jet_cov
#print axioms turns_recurrence

end MAIS.CoinLine.Parity.Val
