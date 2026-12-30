import KSFullCSRule

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

def midpoint (A B : Forms N) := (1/2:ℝ) • (A+B)

variable {A B : Forms N}

theorem along (a : smooth A) (b : smooth B) (u v : V) :
    variation A (A-B) u v =
      field A u v - field B u v + bracket ((A-B) u) ((A-B) v) ∧
    variation B (A-B) u v =
      field A u v - field B u v - bracket ((A-B) u) ((A-B) v) ∧
    variation (midpoint A B) (A-B) u v =
      field A u v - field B u v ∧
    field (midpoint A B) u v =
      (1/2:ℝ) • (field A u v + field B u v) - (1/4:ℝ) • bracket ((A-B) u) ((A-B) v) := by
  simp only [variation,cov,field,exterior,midpoint,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.add_apply,ddSub u (a v) (b v),ddSub v (a u) (b u),
    ddScale (f:=A v+B v) u ((a v).add (b v)),ddScale (f:=A u+B u) v ((a u).add (b u)),
    ddAdd u (a v) (b v),ddAdd v (a u) (b u),bracket,smul_mul_assoc,mul_smul_comm,
    add_mul,mul_add,sub_mul,mul_sub]
  exact ⟨by module,by module,by module,by module⟩

theorem crossIdentity (a : smooth A) (b : smooth B) (x i j k l : V) :
    (cross A (A-B) x i j k l + 4 * cross (midpoint A B) (A-B) x i j k l +
        cross B (A-B) x i j k l) / 6 =
       pair (field A i j x) (field A k l x) - pair (field B i j x) (field B k l x) := by
  obtain ⟨p,q,r,s⟩ := along a b i j
  obtain ⟨p',q',r',s'⟩ := along a b k l
  simp only [cross,p,q,r,s,p',q',r',s',Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
  exact simpson _ _ _ _ _ _

theorem simpsonEdges (a : smooth A) (b : smooth B) (x i j k l : V) :
    (edge (A-B) A x i j k l + 4*edge (A-B) (midpoint A B) x i j k l +
        edge (A-B) B x i j k l) / 6 =
      half A x i j k l - half B x i j k l := by
  rw [derivation (a.sub b) a,derivation (a.sub b) (show smooth (midpoint A B) from a.mid b),
    derivation (a.sub b) b,half,half]
  linear_combination crossIdentity a b x i j k l - crossIdentity a b x i k j l +
    crossIdentity a b x i l j k

end
end KSChern
