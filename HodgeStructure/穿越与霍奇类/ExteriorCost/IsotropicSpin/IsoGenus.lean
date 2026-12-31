import IsoSplit

noncomputable section

namespace IsotropicSpin

open Module

def SectionCount (g : ℕ) (d : ℤ) (x : ℕ) : Prop :=
  ((x : ℤ) ≥ d + 1 - (g : ℤ)) ∧
    (x = 0 ∨ (0 ≤ d ∧ ((x : ℤ) = d+1-(g : ℤ) ∨ 2*(x : ℤ) ≤ d+2)))

def TwoLines (g n : ℕ) : Prop :=
  ∃ d e : ℤ, ∃ x y : ℕ, x > 0 ∧ y > 0 ∧
     SectionCount g d x ∧ SectionCount g e y ∧
     d+e ≤ 2*(g : ℤ)-2 ∧ n ≤ x+y

theorem small_sections {d : ℤ} {x g : ℕ} (h : SectionCount g d x)
    (hx : x > 0) (hd : d ≤ 2*(g : ℤ)-2) :
    2*(x : ℤ) ≤ d+2 := by
  unfold SectionCount at h
  omega

theorem two_bound {n g : ℕ} (h : TwoLines g n) : n ≤ g + 1 := by
  obtain ⟨d,e,x,y,hx,hy,a,b,hde,hn⟩ := h
  have hd : 0 ≤ d := ((a.2).resolve_left (Nat.ne_of_gt hx)).1
  have he : 0 ≤ e := ((b.2).resolve_left (Nat.ne_of_gt hy)).1
  have h₁ := small_sections a hx (by omega)
  have h₂ := small_sections b hy (by omega)
  omega

theorem variation {n m g : ℕ} {d : ℤ}
    (hn : SectionCount g d n) (hm : SectionCount g d m) :
    2*n ≤ 2*m + g + 1 := by
  unfold SectionCount at hn hm
  omega

theorem genus_budget {g n m l : ℕ} (hn : 256 ≤ n) (hl : m+128 ≤ l)
    (h : TwoLines g n ∨ ∃ d, SectionCount g d m ∧ SectionCount g d l) :
    255 ≤ g := by
  rcases h with h | ⟨d,hm,h₁⟩
  · have := two_bound h
    omega
  · have := variation h₁ hm
    omega

variable {K E U W : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup W] [Module K W]

theorem forced_genus {g : ℕ} {A B D C G H : E →ₗ[K] E}
    {P Q R S : U →ₗ[K] W} {z : K}
    (he : finrank K E = 512)
    (ha : ∀ x, A (A x)=0) (hb : ∀ x, B (B x)=0)
    (hd : DualPair A D) (hc : DualPair B C)
    (hu : Oppose A B) (hv : Oppose A C)
    (hn : z ≠ 0) (hp : ∀ y, G (H y)+H (G y)=z • y)
    (h : dimNull R S ≤ dimNull P Q)
    (hgeo : TwoLines g (finrank K (A.prodMap P).ker) ∨
      ∃ d, SectionCount g d (dimNull (G.prodMap R) (H.prodMap S)) ∧
        SectionCount g d (dimNull (A.prodMap P) (B.prodMap Q))) :
    255 ≤ g :=
  genus_budget (lower P he ha hd) (jump he ha hb hd hc hu hv hn hp h) hgeo

end IsotropicSpin
