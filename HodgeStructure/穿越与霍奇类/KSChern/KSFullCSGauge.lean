import KSFullCSOrbit

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

variable {A B : Forms N}

def transform (g : Sec N) : Ops N where
  toFun f := (g*f.1,fun i => g*f.2.1 i,fun i j => g*f.2.2 i j)
  map_zero' := by simp; exact ⟨rfl,rfl⟩
  map_add' f h := by
    refine Prod.ext (mul_add _ _ _) (Prod.ext ?_ ?_)
    · exact funext fun _ => mul_add _ _ _
    exact funext fun _ => funext fun _ => mul_add _ _ _

theorem transformInverse {g h : Sec N} (k : g*h=1) : transform g * transform h = 1 := by
  apply AddMonoidHom.ext
  intro f
  change (g*(h*f.1),fun i => g*(h*f.2.1 i),fun i j => g*(h*f.2.2 i j)) = f
  simp only [←mul_assoc,k,one_mul]

def frameChange (g : (Sec N)ˣ) : (Ops N)ˣ :=
  ⟨transform g,transform (g⁻¹ : (Sec N)ˣ),transformInverse g.val_inv,transformInverse g.inv_val⟩

def compatible (a : smooth A) (b : smooth B) (J : M ℝ) (g : Sec N) :=
  ∀ i, anti b J i g = g * anti a J i 1

theorem intertwine {a : smooth A} {b : smooth B} {J : M ℝ} {g : Sec N}
    (h : compatible a b J g) (f : Sec N) (i : C) :
    anti b J i (g*f) = g * anti a J i f := by
  rw [leibniz,h i,unitGauge a J i f,mul_assoc,←mul_add]

theorem operatorCovariance {a : smooth A} {b : smooth B} {J : M ℝ} {g : Sec N}
    (h : compatible a b J g) : bar b J * transform g = transform g * bar a J := by
  apply AddMonoidHom.ext
  intro f
  refine Prod.ext (mul_zero _).symm (Prod.ext ?_ ?_)
  · exact funext fun i => intertwine h _ i
  funext i j
  change anti b J i (g*f.2.1 j) - anti b J j (g*f.2.1 i) = g * (_ - _)
  rw [intertwine h,intertwine h,mul_sub]

theorem barConjugate {a : smooth A} {b : smooth B} {J : M ℝ}
    {g : (Sec N)ˣ} (h : compatible a b J g) :
    bar b J = (frameChange g : Ops N) * bar a J * ((frameChange g)⁻¹ : (Ops N)ˣ) := by
  have e : bar b J * (frameChange g : Ops N) = (frameChange g : Ops N) * bar a J :=
    operatorCovariance h
  rw [←e,mul_assoc,Units.mul_inv,mul_one]

end
end KSChern
