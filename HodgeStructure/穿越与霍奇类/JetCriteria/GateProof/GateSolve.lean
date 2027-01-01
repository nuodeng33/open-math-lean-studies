import GatePivot
namespace Gate
open Module
variable {K L V : Type*} [Field K] [AddCommGroup L] [Module K L]
  [AddCommGroup V] [Module K V] [FiniteDimensional K L]
variable {A : ℕ → Submodule K L} {B : ℕ → Submodule K V}
  {c : ℕ → ℕ} {R : L →ₗ[K] V}


theorem next {a b : ℕ} {t : L} {φ : V →ₗ[K] K}
    (H : Flags A B) (hc : Monotone c) (h : Test A B c R)
    (p : Pivot A B c R a b t φ) :
    ∃ s, b ≤ s ∧ s ≤ a ∧ room c s ∧
       Test A B (spend c s) (R - (φ.comp R).smulRight (R t)) := by
  obtain ⟨s,hbs,hsa,hs,same⟩ := first hc p.pos p.room
  refine ⟨s,hbs,hsa,hs,?_⟩
  let R' := R - (φ.comp R).smulRight (R t)
  intro l r hlr
  have hw : loss R' (A r) (B l) + c l ≤ c r :=
    (Nat.add_le_add_right (noIncrease H p l r) _).trans (h l r hlr)
  change loss R' (A r) (B l) + spend c s l ≤ spend c s r
  by_cases hr : s ≤ r
  · by_cases hl : s ≤ l
    · have hpos : c (s-1) < c s := hs.2
      have := hc hl
      unfold spend
      rw [ite_eq_left hl,ite_eq_left hr]
      omega
    rcases lt_or_ge r a with hsmall | hlarge
    · have hzero : loss R (A r) (B l) = 0 := by
        apply (lossZero _ _ _).mpr
        intro x hx
        rw [p.miss r hsmall x hx]
        exact (B l).zero_mem
      have hz : loss R' (A r) (B l) = 0 :=
        Nat.eq_zero_of_le_zero ((noIncrease H p l r).trans (le_of_eq hzero))
      rw [hz,zero_add]
      exact spendMono hc hs hlr
    let i := min l (b-1)
    have hi : i ≤ l := min_le_left _ _
    have he : c i = c l := same l (lt_of_not_ge hl)
    have hb : B i ≤ φ.ker := (H.out (min_le_right _ _)).trans p.early
    have ha : loss R' (A r) (B i) + 1 = loss R (A r) (B i) :=
      lossReduce R _ _ t φ p.nz (H.up hlarge p.hit) hb
    have h1 := h i r (hi.trans hlr)
    have h2 := lossAntitone R' (A r) (H.out hi)
    unfold spend
    rw [ite_eq_right hl,ite_eq_left hr]
    omega
  unfold spend
  rw [ite_eq_right hr,ite_eq_right (by omega)]
  exact hw

theorem solve (H : Flags A B) (hc : Monotone c) (h : Test A B c R) :
    Plan A B c R (width R) := by
  generalize he : width R = n
  induction n generalizing c R with
  | zero =>
    rw [(widthZero R).mp he]
    exact .empty c
  | succ n ih =>
    have hn : R ≠ 0 := fun hz => Nat.succ_ne_zero _ (he.symm.trans ((widthZero R).mpr hz))
    obtain ⟨a,b,t,φ,p⟩ := pivot H h hn
    obtain ⟨s,hbs,hsa,hs,hnext⟩ := next H hc h p
    have drop := reduce R t φ p.nz
    rw [he] at drop
    have tail := ih (spendMono hc hs) hnext (Nat.succ.inj drop)
    have van : ∀ x ∈ A (s-1), (φ.comp R) x = 0 := by
      intro x hx
      have hp : 0 < s := hs.1
      rw [LinearMap.comp_apply,p.miss _ (by omega) x hx,map_zero]
    have step := Plan.step (φ.comp R) (R t) hs van (H.out hbs p.out) tail
    rwa [sub_add_cancel] at step

theorem complete (H : Flags A B) (hc : Monotone c) :
    (∃ n, Plan A B c R n) ↔
      Test A B c R ∧ Plan A B c R (width R) ∧
        ∀ n, Plan A B c R n → width R ≤ n := by
  constructor
  · rintro ⟨n,p⟩
    have h := (lower H hc p).1
    exact ⟨h,solve H hc h,fun _ q => (lower H hc q).2⟩
  exact fun h => ⟨_,h.2.1⟩

theorem iffTest (H : Flags A B) (hc : Monotone c) :
    (∃ n, Plan A B c R n) ↔ Test A B c R :=
  ⟨fun h => ((complete H hc).mp h).1,fun h => ⟨_,solve H hc h⟩⟩

end Gate
