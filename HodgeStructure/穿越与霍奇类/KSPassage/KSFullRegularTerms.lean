import KSFullRegularScalar

namespace KSRegular
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V nice reg)
open KSGerm (goodAt)
variable {M N R : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup R] [Module ℂ R]
    {I J : Type} {p : V}

/-- Sections with locally finite support, expressed as germs of finite
sums of constant vectors with holomorphic scalar coefficients. -/
inductive FiniteAt (p : V) : (V → M) → Prop where
  | constant (x : M) : FiniteAt p (fun _ => x)
  | add {u v : V → M} : FiniteAt p u → FiniteAt p v → FiniteAt p (u+v)
  | scale {f : V → ℂ} {u : V → M} :
      germ p f → FiniteAt p u → FiniteAt p (fun z => f z • u z)
  | equal {u v : V → M} : FiniteAt p u → (u =ᶠ[𝓝 p] v) → FiniteAt p v

variable {u v : V → M}

theorem FiniteAt.neg (h : FiniteAt p u) : FiniteAt p (-u) := by
  change FiniteAt p (fun z => -u z)
  simpa only [neg_one_smul] using FiniteAt.scale (scalar (-1:ℂ)) h

theorem FiniteAt.sub (h : FiniteAt p u) (k : FiniteAt p v) : FiniteAt p (u-v) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem FiniteAt.integer (h : FiniteAt p u) (n : ℤ) :
    FiniteAt p (fun z => n • u z) := by
  simpa only [Int.cast_smul_eq_zsmul] using FiniteAt.scale (scalar (n:ℂ)) h

theorem sum (s : Finset I) (F : I → V → M) (h : ∀ i ∈ s, FiniteAt p (F i)) :
    FiniteAt p (fun z => ∑ i ∈ s,F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact FiniteAt.constant _
  | @insert a s e t =>
    simp only [Finset.sum_insert e]
    exact (h a (Finset.mem_insert_self _ _)).add (t fun i m => h i (Finset.mem_insert_of_mem m))

theorem ofReg [FiniteDimensional ℂ M] (h : reg u) (p : V) : FiniteAt p u := by
  let b := Module.finBasis ℂ M
  have e : u = (fun x => ∑ i, b.coord i (u x) • b i) := by
    funext x
    simp_rw [Module.Basis.coord_apply,Module.Basis.sum_repr]
  rw [e]
  exact sum _ (fun i x => b.coord i (u x) • b i)
    (fun i _ => FiniteAt.scale (ofNice (h (b.coord i)) p) (FiniteAt.constant _))

end
end KSRegular