module

public import RankCompetition.TR05.JetTerminalFlexData

/-!
A scalar row test allowing a zero residual or a width reduced by one.
The reduction is paid only when the free right width is short.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Four

variable {B C r n k u p q m t d e l : ℕ}

def fee (n u : ℕ) := if u=0 then n else n*u+1

theorem lift (h : 0 < u) (hk : u < k)
    (hs : k+u ≤ n ∨ (k ≤ n-u+1 ∧ n ≤ m+1))
    (hp : fee n u + m ≤ k*l) :
    ∃ w, w ≤ k ∧ u < w ∧ n*u+1 ≤ w*l ∧ (w+u ≤ n ∨ n ≤ l) := by
  rw [fee,ite_eq_right h.ne'] at hp
  by_cases he : k+u ≤ n ∨ n ≤ l
  · exact ⟨k,le_rfl,hk,by omega,he⟩
  have hc : k ≤ n-u+1 ∧ n ≤ m+1 := hs.resolve_left (by omega)
  have ht := Nat.mul_le_mul_right l hc.1
  rw [add_mul,one_mul] at ht
  have hw : n*u+1 ≤ (n-u)*l := by omega
  have hu : u < n-u := by
    by_contra! h'
    have := Nat.mul_le_mul h' (by omega : l ≤ n)
    rw [mul_comm u] at this
    omega
  exact ⟨n-u,by omega,hu,hw,.inl (by omega)⟩

variable {I : Type} [Fintype I] (D : Net I)

structure Ready (B C : ℕ) (i : I) : Prop where
  stage : D.cost B i + 1 ≤ D.n i
  free : B-D.n (D.f i) ≤ D.low B i
  upper : D.rem B i < B-D.n (D.f i)
  cut : B-D.n (D.f i)+D.rem B i ≤ D.n i ∨
        (B-D.n (D.f i) ≤ D.n i-D.rem B i+1 ∧ D.n i ≤ (∑ j ∈ (D.busy i)ᶜ, D.n j)+1)
  pay : fee (D.n i) (D.rem B i)+(∑ j ∈ (D.busy i)ᶜ, D.n j) ≤
        (B-D.n (D.f i))*D.gap C i

theorem room {i : I} (h : Ready D B C i) (hp : 0 < D.n i) :
    D.n (D.f i)+D.slots i ≤ C := by
  have ht := h.pay
  have hn : 0 < fee (D.n i) (D.rem B i) := by unfold fee; split <;> omega
  by_contra! he
  rw [show D.gap C i = 0 by unfold Net.gap; omega,mul_zero] at ht
  omega

theorem total {i : I} (h : Ready D B C i) (hp : 0 < D.n i) :
    D.charge B C i + D.slack B i ≤ B*C := by
  have ht := h.pay
  have he : fee (D.n i) (D.rem B i) = D.n i * D.rem B i + 1 + D.slack B i := by
    unfold fee Net.slack
    split
    · rename_i h₀
      rw [h₀,mul_zero]
      omega
    · omega
  have hs := room D h hp
  have hl : C-D.n (D.f i) = D.slots i + D.gap C i := by unfold Net.gap; omega
  have h₀ := congrArg ((B-D.n (D.f i))*·) hl
  rw [mul_add] at h₀
  have h₁ : (B-D.n (D.f i))*(C-D.n (D.f i)) ≤ B*C :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  dsimp only [Net.charge, Net.price]
  omega

theorem pack (hc : ∑ j, D.n j = r) (hA : Fintype.card I < r)
    (hp : ∀ i, 0 < D.n i) (hs : ∀ i, D.n i < B) (hd : ∀ i, D.f i ≠ i)
    (ho : ∀ i, i ∉ D.F i) (hf : ∀ i, D.f i ∉ D.F i)
    (h : ∀ i, Ready D B C i) : D.Flexible B C r := by
  refine ⟨hc,hA,hp,hs,hd,ho,hf,fun i => room D (h i) (hp i),fun i => (h i).stage,
    fun i => .inr (h i).free,?_,?_,fun i => total D (h i) (hp i)⟩
  · intro i hz
    have hh := (h i).pay
    rw [fee,ite_eq_left hz] at hh
    rw [min_eq_left (h i).free]
    omega
  · intro i hu
    obtain ⟨w,hw,ht,he,hc'⟩ := lift hu (h i).upper (h i).cut (h i).pay
    exact ⟨w,hw,hw.trans (h i).free,ht,he,hc'⟩

end Four

end RankCompetition.TR05.Jet.Terminal
