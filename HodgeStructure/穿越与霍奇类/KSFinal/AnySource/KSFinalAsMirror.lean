import KSFinalAsRead
import Mathlib.Tactic.LinearCombination

namespace KSFinal
namespace AnySource

open HodgeWidth UniversalSource

variable {ι κ α β : Type*} {S : Set (Vec ι)} {t : Tests α ι} {g : ι → κ}

/-- Data checked only on the original table. The selected maximizing
pairs are closed under simple reflections, possibly up to reversal. -/
structure Frame (S : Set (Vec ι)) (g : ι → κ) (t : Tests α ι) (β : Type*) where
  choose : β → α
  root : β → Vec ι
  act : β → ι → ι
  height : Vec ι →+ ℤ
  positive : ∀ b, 0 < height (root b)
  localize : ∀ a, g (t.l a) = g (t.r a)
  inside : ∀ b i, g i = g (act b i)
  large : ∀ b a, 1 < t.half a → ∃ a', 1 < t.half a' ∧
    ((act b (t.l a) = t.l a' ∧ act b (t.r a) = t.r a') ∨
     (act b (t.l a) = t.r a' ∧ act b (t.r a) = t.l a'))
  closed : ∀ b x, x ∈ S → restrict (act b) x ∈ S
  formula : ∀ b x, x ∈ S → ∀ i,
    t.modulus (choose b) * (x i - x (act b i)) = t.delta (choose b) x * root b i

namespace Frame
variable (f : Frame S g t β)

theorem line (b : β) (i : ι) {x : RatVec ι} (h : Known S x) :
    (t.modulus (f.choose b) : ℚ) * (x i - x (f.act b i)) =
      (x (t.l (f.choose b)) - x (t.r (f.choose b))) * f.root b i := by
  apply Submodule.span_induction
    (p := fun y _ => (t.modulus (f.choose b) : ℚ) * (y i - y (f.act b i)) =
      (y (t.l (f.choose b)) - y (t.r (f.choose b))) * f.root b i) _ _ _ _ h
  · rintro _ ⟨s,hs,rfl⟩
    simp only [lift]
    exact_mod_cast f.formula b _ hs i
  · simp
  · intro u v _ _ a c
    simp only [Pi.add_apply,add_sub_add_comm,mul_add,add_mul,a,c]
  intro r u _ a
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sub]
  linear_combination r * a

theorem rotate (b : β) {x : RatVec ι} (h : Known S x) :
    Known S (fun i => x (f.act b i)) := by
  let M := Submodule.span ℚ (lift '' S)
  apply Submodule.span_induction
    (p := fun y _ => Known S (fun i => y (f.act b i))) _ _ _ _ h
  · rintro _ ⟨s,hs,rfl⟩
    exact known_letter (f.closed b s hs)
  · exact M.zero_mem
  · exact fun _ _ _ _ p q => M.add_mem p q
  exact fun a _ _ p => M.smul_mem a p

theorem rotate_letter (b : β) {s : Vec ι} (h : s ∈ letters S (blocks g) t) :
    restrict (f.act b) s ∈ letters S (blocks g) t := by
  obtain ⟨sig,y,hy,e⟩ := decomposition.mp h.1
  constructor
  · refine decomposition.mpr ⟨fun i => sig _,_,f.rotate b hy,?_⟩
    intro i j hij
    exact e _ _ (((f.inside b i).symm.trans hij).trans (f.inside b j))
  intro a p
  obtain ⟨d,q,eq⟩ := f.large b a p
  unfold restrict
  rcases eq with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r,h.2 d q]
  rw [l,r,h.2 d q]

theorem move (b : β) {s : Vec ι} (h : s ∈ letters S (blocks g) t) :
    s - t.pairing (f.choose b) s • f.root b = restrict (f.act b) s := by
  obtain ⟨_,y,hy,e⟩ := decomposition.mp h.1
  funext i
  have p := f.line b i hy
  rw [← e _ _ (f.inside b i),← e _ _ (f.localize (f.choose b))] at p
  have k : t.modulus (f.choose b) * (s i - s (f.act b i)) =
        t.delta (f.choose b) s * f.root b i := by
    unfold Tests.delta
    exact_mod_cast p
  rw [t.pair_eq _ ((letter_iff _ t).mp h).2, mul_assoc] at k
  have l := mul_left_cancel₀ (ne_of_gt (t.modpos _)) k
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,restrict]
  omega

def chamber : Chamber (letters S (blocks g) t) β where
  root := f.root
  reading := fun b => t.pairing (f.choose b)
  height := f.height
  positive := f.positive
  additive := fun _ _ _ p q => t.integral_add _ (t.all_exact p) (t.all_exact q)
  reflect_mem b _ h := by rw [f.move b h]; exact f.rotate_letter b h
  string_mem b _ h p := by
    have e := f.move b h
    rw [t.one_of_pos _ h.1.1 h.2 p,one_smul] at e
    rw [e]
    exact f.rotate_letter b h

theorem path [Finite ι] (n : ℕ) (x : Vec ι) (d : f.chamber.dominant x) :
    f.chamber.Path n x ↔ Occurs S (blocks g) t n x :=
  (f.chamber.word_iff (signs _ t) (letters_finite _ t) n x d).symm.trans
    (realizes _ t).symm

end Frame

end AnySource
end KSFinal
