module

public import LogRank.ChoiceTreeRealize

/-! Every admissible retained rectangle contains a pullback from a large rectangle of the selected child. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock JointAddress JointSelect
variable {s ℓ j p v : ℕ} {t ε : ℝ}

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  {f : X → Y → Bool} {g : A → B → Bool}

omit [Fintype X] in
theorem representative (R : Finset (Input X A)) (x : W X 3) (i : Branch) :
    ∃ l : ↥(proj R x i) → ↥R, ∀ a, (l a).val.1 = x ∧ (l a).val.2 i = a.val := by
  have he (a : proj R x i) : ∃ w ∈ sectionAt R x, w i = a.val :=
    mem_image.mp a.property
  choose w hw h using he
  exact ⟨fun a => ⟨(x,w a),in_section (hw a)⟩,fun a => ⟨rfl,h a⟩⟩

variable [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]

theorem inside (hf : Mixed f (b+8)) (hc : b+1 ≤ 4*c)
    (g : A → B → Bool) {R : Finset (Input X A)} {S : Finset (Input Y B)}
    (hr : Fintype.card (Input X A) ≤ 2^b*R.card)
    (hs : Fintype.card (Input Y B) ≤ 2^b*S.card) :
    ∃ (U : Finset A) (V : Finset B),
      Fintype.card A ≤ 2^c*U.card ∧ Fintype.card B ≤ 2^c*V.card ∧
      ∃ (l : ↥U → ↥R) (e : ↥V → ↥S),
        ∀ i j, block (gate f g) R S (l i) (e j) = block g U V i j := by
  obtain ⟨w,hw,hv⟩ := common (many hc hr) (many hc hs)
  obtain ⟨x,hx,y,hy,he⟩ := realize (b := b+5) (s := 3) hf
    (mem_filter.mp hw).2 (mem_filter.mp hv).2 w
  obtain ⟨l,hl⟩ := representative R x w
  obtain ⟨e,ht⟩ := representative S y w
  refine ⟨proj R x w,proj S y w,(mem_filter.mp hx).2,(mem_filter.mp hy).2,l,e,?_⟩
  intro i j
  change gate f g (l i).val (e j).val = g i.val j.val
  rw [gate,(hl i).1,(ht j).1,he,(hl i).2,(ht j).2]

end LogRank.ChoiceTree
