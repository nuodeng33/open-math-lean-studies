import FaceSelectReynolds

/-! Pointwise null-cone transfer from small active tori to all slack variables. -/
namespace FaceSelect

variable {I J D R K : Type*} [AddCommMonoid D]
  [Field K] [CommRing R] [Algebra K R]

/-- Numerical and algebraic input from an orbit projection. The separating
equation vanishes in W, the subspace of functions vanishing on the orbit. -/
def Projected (G : Grading D R) (x : R →ₐ[K] K) (L : I → D →+ ℤ)
    (s : Finset I) (r t m M : ℕ) : Prop :=
  ∃ a b δ : ℕ, a ≤ r ∧ b ≤ t + s.card ∧ Box a b m M δ ∧
    ∃ (o : R →ₐ[K] K) (W : Submodule K R) (P : R →ₗ[K] R) (f : R),
      f ∈ W ∧ o f ≠ 0 ∧ W ≤ LinearMap.ker x.toLinearMap ∧
      P 1 = 1 ∧ (∀ p ∈ W, P p ∈ W) ∧
      (∀ p, o p = 0 → o (P p) = 0) ∧
      P f ∈ Submodule.span K (summands G o L s δ)

theorem projected_test {G : Grading D R} {x : R →ₐ[K] K} {L : I → D →+ ℤ}
    {s : Finset I} {r t m M c : ℕ}
    (hm : 1 ≤ m) (hM : 1 ≤ M) (hs : s.card ≤ c)
    (h : Projected G x L s r t m M) :
    ∃ d, EqSeen G (evalAt x) L s d ∧ G.cost d ≤ cap r (t+c) m M := by
  obtain ⟨a,b,δ,ha,hb,hbox,o,W,P,f,hf,ho,hx,h1,hw,hz,hcomp⟩ := h
  obtain ⟨d, hd, hδ⟩ := homogeneous hcomp (average hf ho hx h1 hw hz)
  exact ⟨d, hd, hδ.trans ((box_degree hm hM hbox).trans
    (cap_mono hm hM ha (hb.trans (Nat.add_le_add_left hs _))))⟩

variable [Fintype J] [Fintype I]

def SmallOrbits (G : Grading D R) (x : R →ₐ[K] K)
    (A : I → J → ℤ) (u : D →+ (J → ℤ)) (r t m M : ℕ) : Prop :=
  ∀ s : Finset I, s.card ≤ Fintype.card J → LinearIndepOn ℚ (row A) (s : Set I) →
    (∃ d, EqSeen G (evalAt x) (weight A u) s d) →
    Projected G x (weight A u) s r t m M

omit [Fintype I] in
theorem eq_test {G : Grading D R} {x : R →ₐ[K] K}
    {A : I → J → ℤ} {u : D →+ (J → ℤ)} {r t m M : ℕ}
    (hm : 1 ≤ m) (hM : 1 ≤ M) (horb : SmallOrbits G x A u r t m M) :
    EqTest G (evalAt x) A u (cap r (t + Fintype.card J) m M) := by
  intro s hs hi h
  exact projected_test hm hM hs (horb s hs hi h)

theorem null_bound {G : Grading D R} {x : R →ₐ[K] K} {y : I → K}
    {A : I → J → ℤ} {u : D →+ (J → ℤ)} {B r t m M : ℕ}
    (ha : ∀ i j, A i j ≤ (B : ℤ)) (hu : Costs G u)
    (hm : 1 ≤ m) (hM : 1 ≤ M) (horb : SmallOrbits G x A u r t m M)
    {ι : Type*} (s : Finset ι) (d : ι → D) (p : ι → R) (n : ι → I → ℕ)
    (hparts : ∀ k ∈ s, p k ∈ G.part (d k) ∧ 0 < Total G (d k) (n k) ∧
      ∀ i, weight A u i (d k) = (n k i : ℤ))
    (hne : (∑ k ∈ s, x (p k) * slackVal y (n k)) ≠ 0) :
    ∃ e q l, Full G (evalAt x) (weight A u) y e q l ∧
      Total G e l ≤ (1 + Fintype.card I * B) * cap r (t + Fintype.card J) m M :=
  from_sum ha hu (eq_test hm hM horb) s d p n hparts hne

end FaceSelect
