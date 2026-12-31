import Triangular
import Mathlib.Algebra.Group.Subgroup.Ker

namespace BitWindows.Bits

variable {W X Y : Type*} [AddCommGroup W] [AddCommGroup Y]
  (B : Bits W X)

theorem values (a : W) (x : X) : B.bit a x = 0 ∨ B.bit a x = 1 := by
  have h : B.bit a x * (B.bit a x - 1) = 0 := by
    rw [mul_sub, B.idem, mul_one, sub_self]
  rcases Int.mul_eq_zero.mp h with u | u
  · exact Or.inl u
  · exact Or.inr (sub_eq_zero.mp u)

def Test (k : ℕ) (f : X → ℤ) : Prop :=
  ∃ l : List W, l.length ≤ k ∧ B.depends l f

def Common (v : (X → ℤ) → Y) (k : ℕ) : Prop :=
  ∀ l : List W, l.length ≤ k+1 → ∃ F : (X → ℤ) →+ Y,
    ∀ f : X → ℤ, B.Test k f → B.depends l f → v f = F f

def agrees (a : W) (t : List W) (c : ℤ) (x y : X) : Prop :=
  B.bit a y = c ∧ ∀ u ∈ t, B.bit u x = B.bit u y

noncomputable def slice (a : W) (t : List W) (c : ℤ) (f : X → ℤ) (x : X) : ℤ := by
  classical
  exact if h : ∃ y, B.agrees a t c x y then f h.choose else 0

variable {B} {a : W} {t : List W} {f : X → ℤ}

theorem sliceAt (h : B.depends (a::t) f) (c : ℤ) (x : X) (hx : B.bit a x = c) :
    B.slice a t c f x = f x := by
  classical
  have ex : ∃ y, B.agrees a t c x y := ⟨x,hx,fun _ _ => rfl⟩
  unfold slice
  rw [dite_eq_left ex]
  apply h
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact ex.choose_spec.1.trans hx.symm
  · exact (ex.choose_spec.2 _ hu).symm

theorem sliceDepends (h : B.depends (a::t) f) (c : ℤ) :
    B.depends t (B.slice a t c f) := by
  classical
  intro x y hxy
  unfold slice
  split <;> split
  · rename_i hx hy
    apply h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hx.choose_spec.1.trans hy.choose_spec.1.symm
    · exact ((hx.choose_spec.2 u hu).symm.trans (hxy u hu)).trans (hy.choose_spec.2 u hu)
  · rename_i hx hy
    exact (hy ⟨hx.choose,hx.choose_spec.1,fun u hu =>
      (hxy u hu).symm.trans (hx.choose_spec.2 u hu)⟩).elim
  · rename_i hx hy
    exact (hx ⟨hy.choose,hy.choose_spec.1,fun u hu =>
      (hxy u hu).trans (hy.choose_spec.2 u hu)⟩).elim
  · rfl

def mask (B : Bits W X) (a : W) : (X → ℤ) →+ (X → ℤ) :=
  AddMonoidHom.mk' (fun f x => B.bit a x * f x) (by
    intro f g
    funext x
    exact mul_add _ _ _)

theorem masked (B : Bits W X) (a : W) (l : List W) :
    B.mask a (B.mon l) = B.mon (a::l) := by
  funext x
  exact (B.cons a l x).symm

theorem division (h : B.depends (a::t) f) :
    f = B.slice a t 0 f + B.mask a (B.slice a t 1 f - B.slice a t 0 f) := by
  funext x
  change _ = B.slice a t 0 f x + B.bit a x * (B.slice a t 1 f x - B.slice a t 0 f x)
  rcases B.values a x with hx | hx
  · rw [hx,zero_mul,add_zero,sliceAt h 0 x hx]
  · rw [hx,one_mul,sliceAt h 1 x hx]; abel

theorem generateTests (x₀ : X) (h : B.depends t f)
    (P : AddSubgroup (X → ℤ)) (base : ∀ u : List W, u.Sublist t → B.mon u ∈ P) : f ∈ P := by
  induction t generalizing P f with
  | nil =>
    have constant : f = f x₀ • B.mon [] := by
      funext x
      rw [Pi.smul_apply,zsmul_eq_mul,Int.cast_id]
      simpa only [mon,List.map_nil,List.prod_nil,mul_one] using
        h x x₀ (by intro a ha; simp at ha)
    rw [constant]
    exact P.zsmul_mem (base [] (.refl _)) _
  | cons a t ih =>
    have h₀ : B.slice a t 0 f ∈ P :=
      ih (sliceDepends h 0) P (fun u hu => base u (hu.cons a))
    have h₁ : ∀ c, B.slice a t c f ∈ P.comap (B.mask a) := by
      intro c
      apply ih (sliceDepends h c)
      intro u hu
      rw [AddSubgroup.mem_comap,masked]
      exact base (a::u) (hu.cons_cons a)
    rw [division h]
    exact P.add_mem h₀ ((P.comap (B.mask a)).sub_mem (h₁ 1) (h₁ 0))

variable {k : ℕ} {v : (X → ℤ) → Y}

theorem toCoherent (h : B.Common v k) : B.Coherent v k := by
  intro l hl
  obtain ⟨F,hF⟩ := h l hl
  exact ⟨F,fun u hu hs => hF _ ⟨u,hu,B.subsetMon (fun _ it => it)⟩ hs⟩

theorem fromMonomials (x₀ : X) (h : B.Common v k)
    (P : AddSubgroup ((X → ℤ) × Y))
    (base : ∀ u : List W, u.length ≤ k → pair v (B.mon u) ∈ P)
    (hf : B.Test k f) : pair v f ∈ P := by
  obtain ⟨l,hl,hs⟩ := hf
  obtain ⟨F,hF⟩ := h l (by omega)
  let A := (AddMonoidHom.id (X → ℤ)).prod F
  have recast : ∀ g, B.Test k g → B.depends l g → A g = pair v g := by
    intro g hg ht
    exact Prod.ext rfl (hF _ hg ht).symm
  rw [← recast f ⟨l,hl,hs⟩ hs]
  change f ∈ P.comap A
  apply generateTests x₀ hs
  intro u hu
  have hk := le_trans hu.length_le hl
  rw [AddSubgroup.mem_comap,
    recast _ ⟨u,hk,B.subsetMon (fun _ it => it)⟩ (B.subsetMon hu.subset)]
  exact base u hk

end BitWindows.Bits
