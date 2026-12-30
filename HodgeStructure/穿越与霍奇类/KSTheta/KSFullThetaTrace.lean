import KSFullThetaDeck

namespace KSSeed
open Complex Finset
open scoped Matrix ContDiff
noncomputable section

def solutionPart (c : ℂ) (f : ℂ → ℂ) (j : ℕ) (z : ℂ) :=
  phase j z * f (z+j*I) - c * ladder j z

theorem solutionBase (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    solutionPart c f 0 z = f z := by simp [solutionPart,phaseZero,ladderZero]

theorem solutionShift (c : ℂ) (f : ℂ → ℂ) (j : ℕ) (z : ℂ) :
    phi z * solutionPart c f j (z+I) = solutionPart c f (j+1) z + c := by
  rw [solutionPart,solutionPart,Nat.cast_add,Nat.cast_one,
    phaseAdd,ladderAdd,phaseOne,ladderOne]
  push_cast
  rw [show z+I+↑j*I = z+(↑j+1)*I by ring]
  ring

theorem solutionDiff (c : ℂ) (f : ℂ → ℂ) (h : Differentiable ℂ f) (j : ℕ) :
    Differentiable ℂ (solutionPart c f j) := by
  unfold solutionPart
  exact (((phaseAnalytic _).differentiable (by simp)).mul
      (h.comp (differentiable_id.add_const _))).sub
      (((ladderAnalytic _).differentiable (by simp)).const_mul c)

theorem phiNat (z : ℂ) (k : ℕ) : phi (z+k) = phi z := by
  have p := phasePeriod 1 (k:ℤ) z
  simpa [phaseOne] using p

theorem solutionPeriod (c : ℂ) (f : ℂ → ℂ) (n : ℕ) (p : ∀ z, f (z+n)=f z)
    (j : ℕ) (z : ℂ) :
    solutionPart c f j (z+n) = solutionPart c f j z := by
  have a := phasePeriod j (n:ℤ) z
  have b := ladderPeriod j (n:ℤ) z
  push_cast at a b
  rw [solutionPart,solutionPart,a,b,add_right_comm z,p]

theorem cycleSum (f : ℕ → ℂ) (n : ℕ) (e : f n = f 0) :
    (∑ i ∈ range n, f (i+1)) = ∑ i ∈ range n, f i := by
  have a := sum_range_succ' f n
  rw [sum_range_succ f n,e] at a
  exact (add_right_cancel a).symm

theorem noSingle (c : ℂ) (f : ℂ → ℂ) (h : Differentiable ℂ f)
    (p : ∀ z, f (z+1)=f z) (e : ∀ z, phi z * f (z+I) = f z + c) : c = 0 := by
  have m : Differentiable ℂ (fun z => theta z * f z) := thetaEntire.mul h
  apply forbidden m (fun z => by rw [thetaPeriod,p])
  intro z
  rw [thetaShift,mul_comm (phi z),mul_assoc,e]
  ring

theorem noLarge (c : ℂ) (f : ℂ → ℂ) (h : Differentiable ℂ f)
    (n : ℕ) (hn : 0 < n) (p : ∀ z, f (z+n)=f z)
    (q : ∀ z, phase n z * f (z+n*I) = f z + c * ladder n z) : c = 0 := by
  let F := fun z => ∑ j ∈ range n, solutionPart c f j z
  have hF : Differentiable ℂ F := Differentiable.fun_sum fun j _ => solutionDiff c f h j
  have pF (z) : F (z+n) = F z := sum_congr rfl fun j _ => solutionPeriod c f n p j z
  have qF (z) : phi z * F (z+I) = F z + n*c := by
    have s : solutionPart c f n z = solutionPart c f 0 z := by
      rw [solutionBase,solutionPart,q,add_sub_cancel_right]
    have r := cycleSum (fun j => solutionPart c f j z) n s
    simp only [F,mul_sum,solutionShift,sum_add_distrib,r,sum_const,card_range,nsmul_eq_mul]
  let G := fun z => ∑ j ∈ range n, F (z+j)
  have hG : Differentiable ℂ G := Differentiable.fun_sum fun j _ =>
    hF.comp (differentiable_id.add_const _)
  have pG (z) : G (z+1) = G z := by
    have a := cycleSum (fun j => F (z+j)) n (by rw [Nat.cast_zero,add_zero,pF])
    simp only [G,show ∀ j : ℕ, z+1+j = z+((j+1:ℕ):ℂ) by intro j; push_cast; ring]
    exact a
  have qG (z) : phi z * G (z+I) = G z + n*(n*c) := by
    have r (j : ℕ) : phi z * F (z+I+j) = F (z+j) + n*c := by
      rw [add_right_comm,←qF,phiNat]
    simp only [G,mul_sum,r,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp (noSingle _ G hG pG qG)).resolve_left nz)).resolve_left nz

end
end KSSeed
