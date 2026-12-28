module

public import SignBudget.Model

@[expose] public section

set_option autoImplicit false

open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget

variable {m : ℕ} {S : Pool} {p : Poly}

/-- A repeated product can be read out with lower terms in the old span. -/
theorem Built.last (hs : Built (m+1) S) :
    ∃ (T : Pool) (q : Poly), Built m T ∧ S = T ⊔ Submodule.span ℝ {q} ∧
      q ∈ S ∧ q.natDegree ≤ 2^(m+1) ∧
      (∀ z ∈ S, ∃ a : ℝ, ∃ r ∈ T, z = C a * q + r) ∧
      (∃ u ∈ T, ∃ v ∈ T, q = u * v) := by
  cases hs with
  | @gate _ T f g ht hf hg =>
    have hu := ht.gate hf hg
    exact ⟨T, f*g, ht, rfl, made T f g, hu.bound (made T f g),
      fun _ hz => mem_step.mp hz, f,hf,g,hg,rfl⟩

private theorem pairShape {q : Poly} {T : Pool}
    (ht : Built m T) (hq : q.natDegree ≤ 2^(m+1))
    (split : ∀ z ∈ S, ∃ a : ℝ, ∃ r ∈ T, z = C a * q + r)
    (u v : Poly) (hu : u ∈ S) (hv : v ∈ S) :
    ∃ a : ℝ, ∃ r : Poly, r.natDegree ≤ 3*2^m ∧ u*v = C a*q^2+r := by
  obtain ⟨a,x,hx,rfl⟩ := split u hu
  obtain ⟨b,y,hy,rfl⟩ := split v hv
  have dx := ht.bound hx
  have dy := ht.bound hy
  refine ⟨a*b, C a*(q*y)+C b*(q*x)+x*y, ?_, by rw [map_mul]; ring⟩
  rw [pow_succ] at hq
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
  · exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
  · exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
  · exact natDegree_mul_le.trans (by omega)

private theorem complete (a r α : ℝ) (ha : a ≠ 0) (hα : α ≠ 0)
    (Q B K R D : Poly) (hb : B = C α*Q^2+D) :
    let t := (r/α)/(2*a)
    C a*B^2 + B*K + C a*(C ((2*a)⁻¹)*K)^2 + C r*Q^2 + R =
      C a*(B+C ((2*a)⁻¹)*K+C t)^2 +
      (R - C (r/α)*(D+C ((2*a)⁻¹)*K) - C a*C t^2) := by
  dsimp only
  rw [hb]
  have h1 : C (2*a:ℝ) * C ((2*a)⁻¹) = (1:Poly) := by
    rw [← map_mul, mul_inv_cancel₀ (by exact mul_ne_zero (by norm_num) ha), map_one]
  have h2 : C α * C (r/α) = (C r:Poly) := by
    rw [← map_mul, mul_div_cancel₀ r hα]
  have h3 : C (2*a:ℝ) * C (r/α/(2*a)) = (C (r/α):Poly) := by
    rw [← map_mul, mul_div_cancel₀ _ (by exact mul_ne_zero (by norm_num) ha)]
  rw [map_mul, map_ofNat] at h1 h3
  linear_combination
    -(C α * Q^2 + D) * K * h1
    - Q^2 * h2
    - (C α*Q^2+D+C ((2*a)⁻¹)*K) * h3

/-- When the last two steps are forced to square their leading directions,
the square root lies in the actual preceding program. The omitted remainder
has degree at most three eighths of the degree bound. -/
theorem peel {p : Poly} (hp : Feasible (m+3) p) :
    p.natDegree ≤ 6*2^m ∨ ∃ a : ℝ, ∃ H R : Poly, Feasible (m+2) H ∧
      R.natDegree ≤ 3*2^m ∧ p = C a * H^2 + R := by
  obtain ⟨V,hV,hp'⟩ := hp
  obtain ⟨U,B,hU,_,_,dB,sV,L,hL,J,hJ,hB⟩ := hV.last
  obtain ⟨T,Q,hT,eTU,hQU,dQ,sU,f,hf,g,hg,eQ⟩ := hU.last
  obtain ⟨Z,q,hZ,_,_,dq,sT,_⟩ := hT.last
  obtain ⟨α,D,dD,hQ⟩ := pairShape hZ dq sT f g hf hg
  rw [←eQ] at hQ
  obtain ⟨a,z,hz,rfl⟩ := sV p hp'
  obtain ⟨l,x,hx,rfl⟩ := sU L hL
  obtain ⟨j,y,hy,rfl⟩ := sU J hJ
  obtain ⟨c,v,hv,rfl⟩ := sU z hz
  obtain ⟨b,R,dR,hR⟩ := pairShape hZ dq sT x y hx hy
  let A := a*l*j
  let K := C (a*l)*y+C (a*j)*x+C c
  have hK : K ∈ T :=
    T.add_mem (T.add_mem (scale _ hy) (scale _ hx)) (hT.const_mem _)
  have hv' := hT.bound hv
  have dK := hT.bound hK
  let D₀ := C a*R + v
  have d₀ : D₀.natDegree ≤ 3*2^m := (natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans dR) (by rw [pow_succ] at hv'; omega))
  rw [hB]
  have h :
      C a * ((C l*Q+x)*(C j*Q+y)) + (C c*Q+v) =
      C A*Q^2 + Q*K + C (a*b)*q^2 + D₀ := by
    dsimp only [A,K,D₀]
    simp only [map_mul]
    linear_combination C a * hR
  rw [h]
  have hi : (C (a*b)*q^2).natDegree ≤ 4*2^m := by
    rw [pow_succ] at dq
    exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))
  rw [show 2^(m+2) = 4*2^m by ring] at dQ
  rw [pow_succ] at dK
  by_cases ha : A = 0
  · left
    rw [ha,map_zero,zero_mul,zero_add]
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (natDegree_mul_le.trans (by omega)) (by omega))) (by omega))
  by_cases hα : α = 0
  · left
    rw [hα,map_zero,zero_mul,zero_add] at hQ
    rw [hQ]
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le ?_ (by omega))) (by omega)
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega)))
      (natDegree_mul_le.trans (by omega)))
  right
  have hTU : T ≤ U := by rw [eTU]; exact le_sup_left
  have hK₁ := scale ((2*A)⁻¹) hK
  obtain ⟨η,R₁,dR₁,hR₁⟩ := pairShape hZ dq sT _ _ hK₁ hK₁
  have hE := complete A (a*b - A*η) α ha hα q Q K (D₀-C A*R₁) D hQ
  dsimp only at hE
  have fixup : C A*Q^2 + Q*K + C (a*b)*q^2 + D₀ =
      C A*Q^2 + Q*K + C A*(C ((2*A)⁻¹)*K)^2 + C (a*b-A*η)*q^2 + (D₀-C A*R₁) := by
    rw [map_sub,map_mul C A η]
    linear_combination - C A * hR₁
  rw [fixup]
  have dK₁ := hT.bound hK₁
  rw [pow_succ] at dK₁
  refine ⟨A,_,_,⟨U,hU,U.add_mem (U.add_mem hQU (hTU hK₁)) (hU.const_mem _)⟩,?_,hE⟩
  apply (natDegree_sub_le _ _).trans
  refine max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
    ((natDegree_C_mul_le _ _).trans (by rw [natDegree_pow,natDegree_C]; omega))
  · exact (natDegree_sub_le _ _).trans (max_le d₀ ((natDegree_C_mul_le _ _).trans dR₁))
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le dD (by omega)))

end SignBudget
