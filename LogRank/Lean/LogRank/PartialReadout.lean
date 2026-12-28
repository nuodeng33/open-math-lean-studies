module

public import LogRank.OneSidedCube
public import LogRank.ProfileSize

/-! Pulling back a partial list of certificates to the actual rows
of a Boolean cube. Holes are unavailable to either side of the
shattering test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {s : X → ℝ} {c : ℝ} {n m d : ℕ}

omit [Fintype X] [Fintype Y] in
theorem localMask.pull (l : Y → X) (y : Y) (h : localMask z t (l y) s c) :
    localMask (z ∘ l) t y (s ∘ l) c := by
  rcases h with h|⟨hc,d,v,hv,hx,hs⟩
  · exact Or.inl h
  exact Or.inr ⟨hc,d,v,hv,hx,fun i hi => hs _ hi⟩

theorem affordable_all [Nonempty X] (hd : 0 < d)
    (h : ∀ x, 8*t*(z x ⬝ᵥ z x) ≤ d) : affordable z t d := by
  refine ⟨hd,?_⟩
  have hp := fair_law X
  rw [Finset.mul_sum]
  apply le_trans _ (show ∑ i, fair X i * (d:ℝ) ≤ (d:ℝ) by
    rw [← Finset.sum_mul,hp.2,one_mul])
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i) (hp.1 i)

def spec (f : X → Fin m → Bool) (P : X → Fin m → Prop) (x : X) (i : Fin m) (b : Bool) :=
  f x i = b ∧ (b = true → P x i)

omit [Fintype X] in
theorem spec_ok (f : X → Fin m → Bool) (P : X → Fin m → Prop) :
    Profile.Consistent (spec f P) :=
  fun _ _ _ _ h1 h2 => h1.1.symm.trans h2.1

variable {f : X → Fin m → Bool} {P : X → Fin m → Prop}
  {S : Finset X} {D₀ : Finset (Fin m)}

omit [Fintype X] in
theorem realize {k : ℕ} (hh : Profile.Shattered (spec f P) S D₀)
    (hk : k ≤ D₀.card) :
    ∃ (j : Fin k → Fin m) (l : (Fin k → Bool) → X),
      ∀ x i, f (l x) (j i) = x i ∧ (x i = true → P (l x) (j i)) := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card ↥D₀ by simpa using hk)
  let j := g.trans (⟨Subtype.val,Subtype.val_injective⟩ : ↥D₀ ↪ Fin m)
  choose l _ hl using fun x : Fin k → Bool => hh (Function.extend j x (fun _ => false))
  refine ⟨j,l,fun x i => ?_⟩
  have hh' := hl x (j i) (g i).property
  rw [Function.Injective.extend_apply j.injective] at hh'
  exact hh'

omit [Fintype X] in
theorem partial_vc (ht : 0 ≤ t) (hd : 0 < d)
    (hr : ∀ x, 8*(n*t)*(z x ⬝ᵥ z x) ≤ d) (hn : 32 ≤ (1+4*c)^n)
    (hc : ∀ i x, P x i → localMask z t x (fun y => signedBit (f y i)) c)
    (hh : Profile.Shattered (spec f P) S D₀) :
    D₀.card ≤ dimension (Fintype.card Z) d := by
  let m' := d*height (Fintype.card Z+1)+3
  have hm' : 0 < m' := by unfold m'; omega
  by_contra! hbig
  obtain ⟨j,l,hl⟩ := realize (k := 8*m') hh hbig.le
  have ha : affordable (z ∘ l) (n*t) d := affordable_all hd (fun i => hr (l i))
  have hu (i : Fin (8*m')) (x : Fin (8*m') → Bool) (hx : x i = true) :
      Separates (kernel t (z ∘ l)) x (readBit i) c := by
    have he : readBit i = (fun y => signedBit (f y (j i))) ∘ l :=
      funext fun w => congrArg signedBit (hl w i).1.symm
    rw [he]
    exact ((hc (j i) (l x) ((hl x i).2 hx)).pull l x).separates ht
  have he : 2*m' ≤ m' := cap_cube hm' ht ha hn hu
  omega

end LogRank.Angle
