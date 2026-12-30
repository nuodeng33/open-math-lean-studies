import KSFullCSFinite

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

def e (i : C) : V := Pi.single i 1

theorem expand (u : V) : (∑ i, u i • e i) = u := by
  funext j
  simp [e,Pi.single_apply]

variable {A : Forms N}

theorem firstVariable (s : smooth A) (v : V) :
    ∃ L : V →ₗ[ℝ] Values N, ∀ u, L u = field A u v :=
  ⟨⟨⟨fun u => field A u v,fun u w => fieldAdd s u w v⟩,fun c u => fieldScale s u v c⟩,
   fun _ => rfl⟩

theorem coordinates (s : smooth A) (u v x : V) :
    field A u v x =
        ∑ i, ∑ j, (u i*v j) • field A (e i) (e j) x := by
  obtain ⟨L,h⟩ := firstVariable s v
  have k (t : V) : field A t v = ∑ j, v j • field A t (e j) := by
    obtain ⟨Q,r⟩ := firstVariable s t
    have a := congrArg Q (expand v)
    rw [map_sum] at a
    simp only [map_smul] at a
    simp only [r] at a
    rw [skewField,←a]
    simp only [show ∀ j, field A (e j) t = -field A t (e j) from fun j => skewField _ _ _,
      smul_neg,sum_neg_distrib,neg_neg]
  have a := congrArg L (expand u)
  rw [map_sum] at a
  simp only [map_smul] at a
  simp only [h] at a
  rw [←a]
  simp only [k,Finset.sum_apply,Pi.smul_apply,smul_sum,smul_smul]

theorem continuousField (s : smooth A) (x : V) :
    Continuous (fun p : V × V => field A p.1 p.2 x) := by
  rw [show (fun p : V × V => field A p.1 p.2 x) =
      (fun p : V × V => ∑ i, ∑ j, (p.1 i*p.2 j) • field A (e i) (e j) x)
      from funext fun p => coordinates s _ _ _]
  fun_prop

omit [Fintype N] [DecidableEq N] in
theorem continuousA (A : Forms N) (x : V) :
    Continuous (fun u => A u x) := by
  have r (u : V) : A u x = ∑ i, u i • A (e i) x := by
    have a := congrArg A (expand u)
    rw [map_sum] at a
    simp only [map_smul] at a
    exact (congrFun a x).symm.trans (by simp only [Finset.sum_apply,Pi.smul_apply])
  rw [show (fun u => A u x) = (fun u : V => ∑ i, u i • A (e i) x) from funext r]
  fun_prop

end
end KSChern
