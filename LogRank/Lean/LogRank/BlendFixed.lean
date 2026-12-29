module

public import LogRank.BlendStart

/-! A communication theorem at distinct rank and Euclidean thresholds. The price survives arbitrary row and column maps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Blend

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression Grade LogRankConjecture
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

variable {v C j K m a p : ℕ}
set_option exponentiation.threshold 70000


variable {g : X → Y → Bool} {A : ℝ}

omit [Fintype I] in
theorem Price.pull (hf : Price (Paths.signed g) A) (l : I → X) (e : L → Y) :
    Price (Paths.signed (fun i j => g (l i) (e j))) A := by
  obtain ⟨H,inst,a,u,hl,hu,he⟩ := hf
  exact ⟨H,inst,a ∘ l,u ∘ e,fun i => hl (l i),fun j => hu (e j),
    fun i j => he (l i) (e j)⟩

variable [Fintype X] [Fintype Y]

theorem Room.rich [Nonempty Y] (h : Room p k v b) (hr : (Paths.signed g).rank ≤ b^p)
    (ha : 0 ≤ A) (he : A ≤ (b:ℝ)^k) (hf : Price (Paths.signed g) A) :
    Angle.Rich (b^1201) g := by
  have hk := h.pos
  have hv := h.scale
  have hb := h.power
  have h₂ : 2 ≤ b := le_trans (by decide) h.support.big
  have hd := budget_length hk hv hb
  rw [← length_eq] at hd
  obtain ⟨d,z,hz⟩ := initial_state h hr ha he hf
  obtain ⟨V,inst,u,z',U,hC,_,hu,hW,_,hen,hrep⟩ :=
    iterate_split hk hv hb h.support hr le_rfl hd hz
  rw [Nat.zero_add] at hen
  exact rich_active h₂ (last_pos _ hk) (by omega) hu hW h.enough
    (budget_count hk hv hb) hC (fun x => (hen x).trans (allowance_final hb h₂))
    (fun x y hy => (hrep x y hy).represents)

theorem Room.protocol (h : Room p k v b) (hr : (commMatrix g).rank + 1 ≤ b^p)
    (ha : 0 ≤ A) (he : A ≤ (b:ℝ)^k) (hf : Price (Paths.signed g) A) :
    Computes g (b^8500) := by
  have h₁ := h.support.big
  have h₂ : 2 ≤ b := by omega
  have hp : p ≤ b := by have := h.support.two;omega
  have hmin : 32 ≤ b^1201 := h₁.trans (Nat.le_self_pow (by decide) _)
  apply Computes.weaken _ (cost_to_cap h₂)
  apply Angle.rich_lists_protocol hmin (height_to_cap h₂ hp (Nat.le_of_succ_le hr))
  intro l r
  refine Or.inl (h.rich ?_ ha he (hf.pull l r))
  exact (Paths.signed_rank _).trans ((Nat.add_le_add_right (rank_pullInputs g l r) 1).trans hr)

end LogRank.Blend
