module

public import LogRank.FoldSelect

/-! Every trial uses the original alphabet. Its directions may still be chosen using the whole history. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}
    {x : X} {K m n h l W a N t : ℕ}


open Drift (regularizer penalty coefficient reserve)
variable {ρ θ : ℝ} {a₀ : ℕ → ℝ} {v : I → ℕ} {q : X → I → ℝ}
    {g : X → Y → Bool} {T T' : X → Finset Y} {y : Y}
    {e : Z ↪ V} {P : Guide n d h} {p : Key Z n → ℝ} {f : Key Z d → ℝ}

variable {g₀ q₀ e₀ p₀ : ℕ} {F : X → Y → Key Z d → ℝ}
    {P₀ : X → Y → Guide n d h} {p' : X → Y → Key Z n → ℝ}

def Series (g : X → Y → Bool) (z : X → Z → ℝ) (w : Z → ℕ) (T : X → Finset Y)
    (b m G : ℕ) (F : X → Y → Key Z d → ℝ)
    (β D : ℝ) (K j c B : ℕ)
    (P₀ : X → Y → Guide n d h) (W : ℕ) (a₀ : ℕ → ℝ) (p' : X → Y → Key Z n → ℝ)
    (ρ : ℝ) (t : ℕ) : Prop :=
  ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ)
    (e : Z ↪ V) (T' : X → Finset Y), Ribbon.Counts (reserve K) (t*j) T T' ∧
    (∀ a, u (e a) = w a) ∧ (∀ x a, z' x (e a) = β^j * z x a) ∧
    Charge w z u z' G B c b K j β t ∧
    ∀ x, ∀ y ∈ T' x, Progress (P₀ x y) W a₀ u G z' x e (p' x y)
      (signal j β D (F x y)) (correction g b m x y) D K j ρ t

theorem Samples.iterate
    (hs : Samples g z w T b m G F β D K j (c+l) B)
    (hw : RangeOK w G) (hB : 2 ≤ B) (hz : Width B c w z) (ht : ∀ x, (T x).Nonempty)
    (P₀ : X → Y → Guide n d h) (W : ℕ) (a₀ : ℕ → ℝ) (p' : X → Y → Key Z n → ℝ)
    (hρ : 0 ≤ ρ) (t : ℕ) :
    Series g z w T b m G F β D K j (c+l) B P₀ W a₀ p' ρ t := by
  induction t with
  | zero =>
    refine ⟨Z,inferInstance,w,β^j • z,Function.Embedding.refl Z,T,?_,
      fun _ => rfl,fun _ _ => rfl,Charge.initial hw hz hB l,fun _ _ _ => start ..⟩
    rw [Nat.zero_mul]
    exact Ribbon.Counts.self ht _
  | succ t ih =>
    obtain ⟨V,inst,u,z',e,T₁,h₁,hu,hz',hc,hr⟩ := ih
    let R := fun x y => aim (P₀ x y) W a₀ u z' x e (p' x y)
    obtain ⟨I,inst',v,q,f,T₂,h₂,hv,hq,hn,hW,htest⟩ :=
      hs T₁ (fun x => (h₁ x).1) h₁.pos (Key V h) R (fun _ _ => aim_le ..)
    obtain ⟨L,inst'',s,r,i,j',H,hi,hj,hri,hrj,he,hp⟩ :=
      glue_charge e f hu hv hz' hq hc hn hW
    refine ⟨L,inst'',s,r,e.trans i,T₂,?_,?_,?_,H,?_⟩
    · rw [Nat.succ_mul]
      exact h₁.trans h₂
    · exact fun a => (hi (e a)).trans (hu a)
    · exact fun x a => (hri x (e a)).trans (hz' x a)
    exact fun x y hy => (hr x y ((h₂ x).1 hy)).step hρ f i j' hi hj hri hrj he
      (hp d) (htest x y hy)

end LogRank.Fold
