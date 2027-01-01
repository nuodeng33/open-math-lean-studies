import RootGateRoot

namespace KSRootGate

variable {k V R : Type} [Field k] [AddCommGroup V] [Module k V]
variable [Ring R] [Algebra k R]

theorem output (c : k) (cs : c ≠ 0) (v : R) :
    v+v = -(c⁻¹ • ((-2*c) • v)) := by
  rw [smul_smul, ← mul_assoc, mul_comm _ (-2 : k), mul_assoc, inv_mul_cancel₀ cs,
      mul_one, neg_smul,neg_neg,two_smul]

theorem reflected
    (s w : V) (q : V →ₗ[k] k) (norm : q w = -2)
    (h hP : V →ₗ[k] R) (base baseP : R)
    (d dP ε η u v Po : R) (c x y a b : k)
    (nz : x ≠ 0 ∨ y ≠ 0) (hs : onSphere x y = a • first + b • last)
    (ee : η * ε = a • u + b • v)
    (cs : c ≠ 0)
    (root : ε * (y⁻¹ • η) = -(c⁻¹ • h w))
    (act : hP w = (-2*c) • v)
    (h₁ : d*d=base+h s) (h₂ : dP*dP=Po)
    (n₁ : d*ε=ε*dP) (n₂ : η*d=dP*η)
    (central : baseP + hP s - Po = (c*q s) • (v-u)) :
    let D := assemble (c*q s) d dP ε (y⁻¹ • η)
    y ≠ 0 ∧ y⁻¹*(x+y)=2 ∧ reflect (reflect s w q) w q = s ∧
    D * D = target (base+h (reflect s w q)) (baseP+hP (reflect s w q)) := by
  obtain ⟨yn,nh,two⟩ := normalize nz hs u v
  refine ⟨yn,two,back s w q norm,?_⟩
  have hn : (y⁻¹ • η) * d = dP * (y⁻¹ • η) := by
    rw [smul_mul_assoc,n₂,mul_smul_comm]
  have he : (y⁻¹ • η) * ε = u+v := by
    rw [smul_mul_assoc,ee,nh]
  have op : v+v = -(c⁻¹ • hP w) := by rw [act]; exact output c cs v
  rw [extend (c*q s) _ _ _ _ _ _ _ _ _ h₁ h₂ n₁ hn he central, root, op,
      update s w q h base cs,update s w q hP baseP cs]

end KSRootGate