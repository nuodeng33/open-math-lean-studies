import KSFullCSTrace

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

def exterior (A : Forms N) (u v : V) := dd u (A v) - dd v (A u)
def field (A : Forms N) (u v : V) := exterior A u v + bracket (A u) (A v)
def cov (A : Forms N) (u : V) (X : Values N) := dd u X + bracket (A u) X
def variation (A B : Forms N) (u v : V) := cov A u (B v) - cov A v (B u)

variable {A B : Forms N}

omit [DecidableEq N] in
theorem smooth.sub (a : smooth A) (b : smooth B) : smooth (A-B) :=
  fun u => (a u).sub (b u)

omit [DecidableEq N] in
theorem smooth.mid (a : smooth A) (b : smooth B) : smooth ((1/2:ℝ) • (A+B)) :=
  fun u => (contDiff_const (c:=(1/2:ℝ))).smul ((a u).add (b u))

theorem skewField (A : Forms N) (u v : V) : field A u v = -field A v u := by
  rw [field,field,exterior,exterior,bracket,bracket]
  abel

theorem smooth.curve (a : smooth A) (u v : V) : ContDiff ℝ ∞ (field A u v) :=
  ((ddSmooth u (a v)).sub (ddSmooth v (a u))).add
    (((a u).mul (a v)).sub ((a v).mul (a u)))

theorem fieldAdd (a : smooth A) (u v w : V) :
    field A (u+v) w = field A u w + field A v w := by
  have k : dd (u+v) (A w) = dd u (A w) + dd v (A w) := by
    funext x
    exact map_add (fderiv ℝ (A w) x) u v
  simp only [field,exterior,k,bracket,map_add,ddAdd w (a u) (a v),add_mul,mul_add]
  abel

theorem fieldScale (a : smooth A) (u v : V) (t : ℝ) :
    field A (t • u) v = t • field A u v := by
  have k : dd (t • u) (A v) = t • dd u (A v) := by
    funext x
    exact map_smul (fderiv ℝ (A v) x) t u
  simp only [field,exterior,k,bracket,map_smul,ddScale v (a u),smul_mul_assoc,
     mul_smul_comm,smul_sub,smul_add]

theorem fieldAdd' (a : smooth A) (u v w : V) :
    field A u (v+w) = field A u v + field A u w := by
  rw [skewField,fieldAdd a,skewField _ v,skewField _ w,neg_add,neg_neg,neg_neg]

theorem fieldScale' (a : smooth A) (u v : V) (t : ℝ) :
    field A u (t • v) = t • field A u v := by
  rw [skewField,fieldScale a,skewField _ v,smul_neg,neg_neg]

theorem fieldDiagonal (A : Forms N) (u : V) : field A u u = 0 := by
  rw [field,exterior,bracket,sub_self,sub_self,zero_add]

end
end KSChern
