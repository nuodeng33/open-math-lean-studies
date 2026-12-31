import IntegralLoops
import TorsorSize

namespace IntegralLoops

abbrev Table := Fin 30 → Fin 28 → ℤ
abbrev ModTable (n : ℕ) := TorsorSpace.Block n (Fin 28) (Fin 30)

def reduce (n : ℕ) (v : Table) : ModTable n :=
  fun j i => (v j i : ZMod n)

variable {Γ : Type} [Group Γ] {G : ℕ → Type} [∀ n, Group (G n)]

structure System (Γ : Type) [Group Γ] (G : ℕ → Type) [∀ n, Group (G n)] where
  ker : Subgroup Γ
  normal : ker.Normal
  atLevel : ℕ → Subgroup Γ
  b : Γ → Table
  translate : ∀ k, k ∈ ker → ∀ g, b (k*g) = b k + b g
  kernelFiniteQuotient : ∀ H : Subgroup Γ, H.FiniteIndex → ker ≤ H →
    ∀ n : ℕ, n ≠ 0 → ∃ m, m ≠ 0 ∧ n ∣ m ∧ atLevel m ≤ H
  finiteAction : ∀ n : ℕ, n ≠ 0 → ∃ S : Subgroup Γ,
    S.FiniteIndex ∧ ∀ g, g ∈ S → ∃ y, b g = n • y
  imageAt : ∀ n : ℕ, AddSubgroup (ModTable n)
  imageSpec : ∀ n, n ≠ 0 → ∀ v, v ∈ imageAt n ↔ ∃ g, g ∈ atLevel n ∧ reduce n (b g) = v
  layers : ∀ n, n ≠ 0 → ∀ p : ℕ, ∀ hp : p.Prime, p ∣ n →
      @TorsorSpace.Layer (ModTable n) _ (imageAt n) p ⟨hp⟩ (Fin 28) (Fin 30) Γ (G n) _ _ _ _

variable (S : System Γ G)

theorem finiteFull (n : ℕ) (hn : n ≠ 0) : S.imageAt n = ⊤ := by
  apply TorsorSpace.geometric_size (S.imageAt n) n hn _ (S.layers n hn)
  intro v
  funext j i
  simp [ModTable, TorsorSpace.Block, ← Nat.cast_smul_eq_nsmul (ZMod n)]

theorem everyModulus (n : ℕ) (hn : n ≠ 0) (x : Table) :
    ∃ g, g ∈ S.atLevel n ∧ ∃ z, x - S.b g = n • z := by
  have h : reduce n x ∈ S.imageAt n := by rw [finiteFull S n hn]; exact AddSubgroup.mem_top _
  obtain ⟨g,hg,he⟩ := (S.imageSpec n hn _).mp h
  have hd (j : Fin 30) (i : Fin 28) : (n : ℤ) ∣ x j i - S.b g j i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hc := congrFun (congrFun he j) i
    change (S.b g j i : ZMod n) = (x j i : ZMod n) at hc
    rw [Int.cast_sub,hc,sub_self]
  choose z hz using hd
  refine ⟨g,hg,z,?_⟩
  funext j i
  simp [hz]

theorem simultaneous (x : Table) : ∃ g, g ∈ S.ker ∧ S.b g = x :=
  integral ({
    ker := S.ker
    normal := S.normal
    atLevel := S.atLevel
    b := S.b
    translate := S.translate
    kernelFiniteQuotient := S.kernelFiniteQuotient
    finiteAction := S.finiteAction
    allFinite := everyModulus S
  } : Data Γ Table) x

end IntegralLoops
