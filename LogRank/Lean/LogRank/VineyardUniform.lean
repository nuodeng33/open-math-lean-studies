module

public import LogRank.VineyardTrim
public import LogRank.VineyardTranslated
public import LogRank.VineyardSmooth

/-! Uniform translation for all degrees in the geometric coefficient norm. One linear dictionary is enough after the cast to affine traces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



variable {S : Finset X} {f : X → ℝ}

def weight (D : ℕ) (F : Series I) : ℝ :=
  ∑ n ∈ range (D+1), (4:ℝ)^n * en (F n)

def powers (D : ℕ) (θ : ℝ) (z : X → I → ℝ) :=
  tensor D θ z (fun _ _ (_ : Unit) => 1)

theorem ones (D : ℕ) (Z : Type) :
    ∀ (_ : Fin D) (_ : Z), en (fun _ : Unit => (1:ℝ)) ≤ 1 := by simp [en_sum]

theorem Prepared.weighted [Nonempty X] (h : Prepared z D r θ S)
    (hf : Trace z S f) (ht : θ ≤ 1/8)
    (c : ℝ) {o : I → ℝ} (ho : en o ≤ 1) (F : Series I) :
    (Fintype.card X:ℝ) ≤ 891/4 * θ^4 * weight D F * Fintype.card X +
      24*r * error S f (prediction D z c o F) := by
  obtain ⟨a,b,u,he,_,hb,hu⟩ := smooth_joint D F ho z h.theta ht
  have hh : prediction D z c o F = fun x => c+a + z x ⬝ᵥ b + (powers D θ z *ᵥ u) x := by
    funext x
    rw [prediction,he]
    simp only [powers,add_assoc]
  rw [hh]
  apply (h.joint_price hf (ones D X) b u (c+a)).trans
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) le_rfl
  change en b ≤ 2*weight D F at hb
  change en u ≤ 64*θ^2*weight D F at hu
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg θ),
    mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ θ^4)]

def Linearization (D : ℕ) (θ : ℝ) (z : X → I → ℝ) (S : Finset X)
    (L : Matrix X (Joint I Unit D) ℝ) : Prop :=
  ∀ f : X → ℝ, AffineOn z S f → ∀ (o : I → ℝ), en o ≤ 1 → ∀ (c : ℝ) (F : Series I),
    (∀ x ∈ S, f x = prediction D z c o F x) →
    ∃ (c' : ℝ) (b : I → ℝ) (u : Joint I Unit D → ℝ),
      (∀ x ∈ S, f x = c' + z x ⬝ᵥ b + (L *ᵥ u) x) ∧
      (∀ v, HasDerivAt (fun s : ℝ => value D F (s • v - o)) (v ⬝ᵥ b) 0) ∧
      en b ≤ 2 * weight D F ∧ en u ≤ 64*θ^2 * weight D F

theorem Prepared.uniform [Nonempty X] (h : Prepared z D r θ S) (ht : θ ≤ 1/8) :
    ∃ (L : Matrix X (Joint I Unit D) ℝ) (T : Finset X), Shared z S (powers D θ z) L ∧
      T ⊆ S ∧ (Fintype.card X:ℝ) ≤ 4*T.card ∧ (∀ x ∈ T, en (L x) ≤ 8) ∧
      Linearization D θ z S L := by
  obtain ⟨L,T,hl,hs,hc,hw⟩ := h.share (ones D X)
  refine ⟨L,T,hl,hs,hc,hw,fun g hg o ho c F hv => ?_⟩
  obtain ⟨a,b,u,he,hd,hb,hu⟩ := smooth_joint D F ho z h.theta ht
  have hr (x : X) (hx : x ∈ S) :
      g x = c+a + z x ⬝ᵥ b + (powers D θ z *ᵥ u) x := by
    rw [hv x hx,prediction,he]
    simp only [powers,add_assoc]
  obtain ⟨v,hv,hd'⟩ := hl.same hg (c+a) b u hr
  exact ⟨c+a,b,v,hv,hd,hb,hd'.trans hu⟩

end LogRank.Vineyard
