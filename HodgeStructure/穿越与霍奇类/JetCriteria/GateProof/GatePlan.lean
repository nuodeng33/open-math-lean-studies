import GateRank
namespace Gate
open Module
variable {K L V : Type*} [Field K] [AddCommGroup L] [Module K L]
  [AddCommGroup V] [Module K V] [FiniteDimensional K L]
variable {A : ℕ → Submodule K L} {B : ℕ → Submodule K V}
  {c : ℕ → ℕ} {R : L →ₗ[K] V}


structure Flags (A : ℕ → Submodule K L) (B : ℕ → Submodule K V) : Prop where
  up : Monotone A
  out : Monotone B
  ground : B 0 = ⊥
  exhaust : ∀ x : L, ∃ i, x ∈ A i

def Test (A : ℕ → Submodule K L) (B : ℕ → Submodule K V)
    (c : ℕ → ℕ) (R : L →ₗ[K] V) : Prop :=
  ∀ l r, l ≤ r → loss R (A r) (B l) + c l ≤ c r

inductive Plan (A : ℕ → Submodule K L) (B : ℕ → Submodule K V) :
    (ℕ → ℕ) → (L →ₗ[K] V) → ℕ → Prop where
  | empty (c : ℕ → ℕ) : Plan A B c 0 0
  | step {c s R n} (f : L →ₗ[K] K) (u : V)
      (avail : room c s) (van : ∀ x ∈ A (s-1), f x = 0) (out : u ∈ B s)
      (tail : Plan A B (spend c s) R n) :
       Plan A B c (R + f.smulRight u) (n+1)

theorem lossAdd {l r s : ℕ} (H : Flags A B)
    (f : L →ₗ[K] K) (u : V) (van : ∀ x ∈ A (s-1), f x = 0) (hout : u ∈ B s) :
    loss (R+f.smulRight u) (A r) (B l) ≤
      loss R (A r) (B l) + if l < s ∧ s ≤ r then 1 else 0 := by
  have h := widthAdd (levelCut R (A r) (B l)) (levelCut (f.smulRight u) (A r) (B l))
  have eq : levelCut (R+f.smulRight u) (A r) (B l) =
      levelCut R (A r) (B l)+levelCut (f.smulRight u) (A r) (B l) := by
    apply LinearMap.ext
    intro x
    exact map_add (B l).mkQ (R x) ((f.smulRight u) x)
  unfold loss
  rw [eq]
  refine h.trans (Nat.add_le_add_left ?_ _)
  by_cases hs : l < s ∧ s ≤ r
  · rw [ite_eq_left hs]
    have eq' : levelCut (f.smulRight u) (A r) (B l) =
        (f.domRestrict (A r)).smulRight ((B l).mkQ u) := by
      apply LinearMap.ext
      intro x
      exact map_smul (B l).mkQ (f x) u
    rw [eq']
    exact lineWidth _ _
  rw [ite_eq_right hs]
  refine le_of_eq ((lossZero _ _ _).mpr ?_)
  intro x hx
  rw [LinearMap.smulRight_apply]
  rcases le_total s l with hsl | hls
  · exact (B l).smul_mem _ (H.out hsl hout)
  by_cases hh : s ≤ l
  · exact (B l).smul_mem _ (H.out hh hout)
  have h' : r ≤ s-1 := by omega
  rw [van x (H.up h' hx),zero_smul]
  exact (B l).zero_mem

theorem lower {n : ℕ} (H : Flags A B) (hc : Monotone c) (p : Plan A B c R n) :
    Test A B c R ∧ width R ≤ n := by
  induction p with
  | empty c =>
    refine ⟨?_,le_of_eq ((widthZero _).mpr rfl)⟩
    intro l r hlr
    have hz : loss (0 : L →ₗ[K] V) (A r) (B l) = 0 :=
      (lossZero _ _ _).mpr fun _ _ => (B l).zero_mem
    rw [hz,zero_add]
    exact hc hlr
  | @step c s R n f u hs van hout _ ih =>
    obtain ⟨h,w⟩ := ih (spendMono hc hs)
    refine ⟨?_,(widthAdd R (f.smulRight u)).trans (Nat.add_le_add w (lineWidth _ _))⟩
    intro l r hlr
    exact refill hc hs hlr (lossAdd H f u van hout) (h l r hlr)

end Gate
