import GatePlan
namespace Gate
open Module
variable {K L V : Type*} [Field K] [AddCommGroup L] [Module K L]
  [AddCommGroup V] [Module K V] [FiniteDimensional K L]
variable {A : ℕ → Submodule K L} {B : ℕ → Submodule K V}
  {c : ℕ → ℕ} {R : L →ₗ[K] V}


structure Pivot (A : ℕ → Submodule K L) (B : ℕ → Submodule K V)
    (c : ℕ → ℕ) (R : L →ₗ[K] V) (a b : ℕ) (t : L) (φ : V →ₗ[K] K) : Prop where
  nz : φ (R t) = 1
  hit : t ∈ A a
  miss : ∀ i, i < a → ∀ x ∈ A i, R x = 0
  out : R t ∈ B b
  early : B (b-1) ≤ φ.ker
  pos : 0 < b
  room : c (b-1) < c a

theorem pivot (H : Flags A B) (h : Test A B c R) (hr : R ≠ 0) :
    ∃ (a b : ℕ) (t : L) (φ : V →ₗ[K] K), Pivot A B c R a b t φ := by
  classical
  have has : ∃ i, ∃ x ∈ A i, R x ≠ 0 := by
    by_contra hb
    apply hr
    apply LinearMap.ext
    intro x
    obtain ⟨i,hi⟩ := H.exhaust x
    by_contra hn
    exact hb ⟨i,x,hi,hn⟩
  let a := Nat.find has
  obtain ⟨t,ht,hne⟩ := Nat.find_spec has
  have left : ∀ i, i < a → ∀ x ∈ A i, R x = 0 := by
    intro i hi x hx
    by_contra hb
    exact Nat.find_min has hi ⟨x,hx,hb⟩
  have same : loss R (A a) (B a) = 0 := by
    have := h a a le_rfl
    omega
  have hb : R t ∈ B a := (lossZero _ _ _).mp same t ht
  have ex : ∃ j, R t ∈ B j := ⟨a,hb⟩
  let b := Nat.find ex
  have hout : R t ∈ B b := Nat.find_spec ex
  have hba : b ≤ a := Nat.find_min' ex hb
  have hp : 0 < b := by
    by_contra bad
    rw [show b=0 by omega, H.ground] at hout
    exact hne hout
  have low : R t ∉ B (b-1) := Nat.find_min ex (show b-1 < b by omega)
  obtain ⟨φ,hφ,hone⟩ := LinearMap.exists_extend_of_notMem
      (0 : (B (b-1)) →ₗ[K] K) low 1
  refine ⟨a,b,t,φ,hone,ht,left,hout,?_,hp,?_⟩
  · intro x hx
    exact DFunLike.congr_fun hφ (⟨x,hx⟩ : B (b-1))
  have hv : loss R (A a) (B (b-1)) ≠ 0 :=
    fun hz => low ((lossZero _ _ _).mp hz t ht)
  have := h (b-1) a (by omega)
  omega

variable {a b : ℕ} {t : L} {φ : V →ₗ[K] K}

theorem noIncrease (H : Flags A B) (p : Pivot A B c R a b t φ)
    (l r : ℕ) :
    loss (R - (φ.comp R).smulRight (R t)) (A r) (B l) ≤ loss R (A r) (B l) := by
  rcases lt_or_ge r a with hr | hr
  · apply le_of_eq_of_le ?_ (Nat.zero_le _)
    apply (lossZero _ _ _).mpr
    intro x hx
    rw [LinearMap.sub_apply,LinearMap.smulRight_apply,LinearMap.comp_apply,
      p.miss r hr x hx,map_zero,zero_smul,sub_zero]
    exact (B l).zero_mem
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  have hm : (x:L) - φ (R x) • t ∈ A r :=
    (A r).sub_mem x.property ((A r).smul_mem _ (H.up hr p.hit))
  refine ⟨⟨_,hm⟩,?_⟩
  change (B l).mkQ (R ((x:L)-φ (R x) • t)) = (B l).mkQ (R x - φ (R x) • R t)
  rw [map_sub,map_smul]

end Gate
