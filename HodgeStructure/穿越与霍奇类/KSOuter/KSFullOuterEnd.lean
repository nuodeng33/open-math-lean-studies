import KSFullOuterScalar

namespace KSOuter
open KSSeed Complex Set
open scoped Matrix
noncomputable section

def box (k : ℕ) := Set.image (fun p : ℝ × ℝ => (p.1:ℂ)+p.2*I)
  (Set.Icc (0:ℝ) k ×ˢ Set.Icc (0:ℝ) k)

theorem inBox (z : ℂ) (k : ℕ) (hk : 0<k) :
    ∃ a b : ℤ, z+k*((a:ℂ)+b*I) ∈ box k := by
  obtain ⟨a,ha⟩ := KSSeed.reduce k hk z.re
  obtain ⟨b,hb⟩ := KSSeed.reduce k hk z.im
  refine ⟨a,b,(z.re+a*k,z.im+b*k),⟨ha,hb⟩,?_⟩
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem inBoth (z : Pair) (k : ℕ) (hk : 0<k) :
    ∃ a : Period, z+displacement (k • a) ∈ box k ×ˢ box k := by
  obtain ⟨a,b,p⟩ := inBox z.1 k hk
  obtain ⟨r,s,q⟩ := inBox z.2 k hk
  refine ⟨((a,b),(r,s)),?_⟩
  rw [KSDegree.repeatPeriod]
  exact ⟨p,q⟩

variable {B : Type*} [Fintype B]

theorem constantEnd (k : ℕ) (hk : 0<k) (f : Ambient B → ℂ)
    (hf : Differentiable ℂ f) (p : ∀ a z, f (z+embed (k • a)) = f z)
    (x y : Ambient B) : f x = f y := by
  apply hf.apply_eq_apply_of_bounded _ x y
  have t : IsCompact (Set.pi Set.univ (fun _ : B => box k ×ˢ box k)) :=
    isCompact_univ_pi fun _ => (KSSeed.compactSquare k).prod (KSSeed.compactSquare k)
  apply (t.image hf.continuous).isBounded.subset
  rintro _ ⟨z,rfl⟩
  choose a ha using fun i => inBoth (z i) k hk
  exact ⟨z+embed (k • a),fun i _ => ha i,p a z⟩

variable {I : Type*} [Fintype I] [DecidableEq I]
    {k : ℕ} {F : I → Slot B} {G : Ambient B → Tensor I}

theorem Commutes.oneScalar (p : Commutes F k G) (s : ∀ i, Splits F i) (hk : 0<k) :
    ∃ c : ℂ, ∀ x, G x = c • (1:Tensor I) := by
  have q (a : Lattice B) (z : Ambient B) : G (z+embed (k • a)) 0 0 = G z 0 0 := by
    rw [p.periodic s hk]
  have h (z : Ambient B) : G z 0 0 = G 0 0 0 :=
    constantEnd k hk (fun z => G z 0 0) (p.entire 0 0) q z 0
  refine ⟨G 0 0 0,?_⟩
  intro z
  rw [p.scalarPoint s hk z,h z]

structure Twisted (F : I → Slot B) (H : AddSubgroup (Lattice B))
    (φ : H → Ambient B → ℂ) (G : Ambient B → Tensor I) : Prop where
  entire : ∀ u v, Differentiable ℂ (fun z => G z u v)
  unit : ∀ a z, φ a z ≠ 0
  law : ∀ a z, G (z+embed a.val)*(φ a z • transition F a.val z) =
    (φ a z • transition F a.val z)*G z

omit [Fintype B] in
theorem repeated (H : AddSubgroup (Lattice B)) [Finite (Lattice B ⧸ H)] :
    ∃ k : ℕ, 0<k ∧ ∀ a : Lattice B, k • a ∈ H := by
  refine ⟨Nat.card (Lattice B ⧸ H),Nat.card_pos,?_⟩
  intro a
  apply (QuotientAddGroup.eq_zero_iff _).mp
  rw [QuotientAddGroup.mk_nsmul]
  exact card_nsmul_eq_zero'

theorem simpleOn (F : I → Slot B) (s : ∀ i, Splits F i)
    (H : AddSubgroup (Lattice B)) [Finite (Lattice B ⧸ H)]
    (φ : H → Ambient B → ℂ) (G : Ambient B → Tensor I) (p : Twisted F H φ G) :
    ∃ c : ℂ, ∀ x, G x = c • (1:Tensor I) := by
  obtain ⟨k,hk,e⟩ := repeated H
  refine Commutes.oneScalar (k:=k) ⟨p.entire,?_⟩ s hk
  intro a z
  have h := p.law ⟨k • a,e a⟩ z
  rw [mul_smul_comm,smul_mul_assoc] at h
  exact smul_right_injective _ (p.unit _ _) h

end
end KSOuter