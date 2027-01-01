import NCRank

namespace NodeCompare
open Module
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem loss (f g : End K V) :
    rk g ≤ rk (f * g) + finrank K (LinearMap.ker f) := by
  let P := LinearMap.range g
  let h := f.domRestrict P
  let u := P.subtype.comp (LinearMap.ker h).subtype
  let v := u.codRestrict (LinearMap.ker f) (fun x => x.2)
  have inj : Function.Injective v := by
    intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker f => z.val) he))
  have k := LinearMap.finrank_le_finrank_of_injective inj
  have sum := h.finrank_range_add_finrank_ker
  have e : LinearMap.range h = LinearMap.range (f*g) :=
    (LinearMap.range_domRestrict P f).trans (LinearMap.range_comp g f).symm
  rw [e] at sum
  unfold rk
  change finrank K P ≤ _
  omega

theorem drop (x : End K V) (k q : ℕ) (h : finrank K (LinearMap.ker x) ≤ q) :
    finrank K V ≤ rk (x^k) + k*q := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul, add_zero]
    apply LinearMap.finrank_le_finrank_of_injective
      (f := (LinearMap.id : V →ₗ[K] V).rangeRestrict)
    intro a b hab
    exact congrArg Subtype.val hab
  | succ k h₁ =>
    rw [pow_succ', Nat.succ_mul]
    have h₂ := loss x (x^k)
    omega

theorem specialRanks (x : End K V) (a q : ℕ) (dim : finrank K V = (a+2)*q)
    (hk : finrank K (LinearMap.ker x) ≤ q) (hT : x^(a+2) = 0) :
    lowerRanks x x (x^a) a q ∧
    LinearMap.range (x^a) = LinearMap.ker (x^2) ∧
    LinearMap.range (x^2) = LinearMap.ker (x^a) := by
  have h₁ := drop x 1 q hk
  have h₂ := drop x 2 q hk
  have h₃ := drop x a q hk
  have h₄ := drop x (a+1) q hk
  rw [pow_one, one_mul] at h₁
  rw [pow_succ', Nat.succ_mul] at h₄
  have d₂ : finrank K V = a*q + 2*q := by rw [dim, Nat.add_mul]
  have ha : a*q ≤ rk (x^2) := by omega
  have hb : 2*q ≤ rk (x^a) := by omega
  have zero : x^a * x^2 = 0 := by rw [← pow_add, hT]
  refine ⟨?_, ?_, ?_⟩
  · unfold lowerRanks
    rw [← pow_two, Nat.succ_mul]
    omega
  · exact (complementary (f:=x^2) (g:=x^a) (by rw [← pow_add, Nat.add_comm 2, hT]) d₂ ha hb).1
  · rw [add_comm] at d₂
    exact (complementary zero d₂ hb ha).1

end NodeCompare
