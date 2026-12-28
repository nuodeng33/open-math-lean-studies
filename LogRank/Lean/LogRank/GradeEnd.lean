module

public import LogRank.GradeSize
public import LogRank.LongMask

/-! Delete all globally inactive letters once, keeping every exact fit
and the entire collection of retained labels at each anchor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Compression Rounds
open scoped Classical
variable {X Y Z : Type} {d k b C G j m : ℕ} {w : Z → ℕ} {z : X → Z → ℝ}
    {g : X → Y → Bool} {U : X → Finset Y}

abbrev Alphabet (z : X → Z → ℝ) := {a : Z // Active z a}

def activeRows (z : X → Z → ℝ) (x : X) (a : Alphabet z) := z x a.val

def wordInclusion (z : X → Z → ℝ) (d : ℕ) : Key (Alphabet z) d ↪ Key Z d where
  toFun a := ⟨a.val.map Subtype.val,by rw [List.length_map]; exact a.property⟩
  inj' a b h := Subtype.ext ((List.map_injective_iff.mpr Subtype.val_injective)
    (congrArg Subtype.val h))

theorem word_inclusion_range (z : X → Z → ℝ) (a : Key Z d)
    (h : ∀ l ∈ a.val, Active z l) : a ∈ Set.range (wordInclusion z d) := by
  let u : Key (Alphabet z) d := ⟨a.val.attachWith (Active z) h,by simpa using a.property⟩
  exact ⟨u,Subtype.ext (List.attachWith_map_subtype_val h)⟩

theorem inactive_word (z : X → Z → ℝ) (a : Key Z d)
    (h : a ∉ Set.range (wordInclusion z d)) (x i : X) : Jet.eval (z i-z x) a = 0 := by
  have he : ¬ ∀ l ∈ a.val, Active z l := fun ht => h (word_inclusion_range z a ht)
  push Not at he
  obtain ⟨l,hl,hn⟩ := he
  have hz (u : X) : z u l = 0 := by_contra fun hx => hn ⟨u,hx⟩
  exact List.prod_eq_zero (List.mem_map.mpr ⟨l,hl,by simp [hz]⟩)

theorem eval_inclusion (z : X → Z → ℝ) (a : Key (Alphabet z) d) (x i : X) :
    Jet.eval (z i-z x) (wordInclusion z d a) =
      Jet.eval (activeRows z i-activeRows z x) a := by
  change ((a.val.map Subtype.val).map (z i-z x)).prod = _
  rw [List.map_map]
  rfl

variable [Fintype Z]

theorem active_eval (z : X → Z → ℝ) (f : Key Z d → ℝ) (x i : X) :
    Jet.eval (activeRows z i-activeRows z x) ⬝ᵥ (fun a => f (wordInclusion z d a)) =
      Jet.eval (z i-z x) ⬝ᵥ f := by
  rw [dotProduct,dotProduct]
  apply Fintype.sum_of_injective (wordInclusion z d) (wordInclusion z d).injective
  · intro a ha
    rw [inactive_word z a ha,zero_mul]
  intro a
  rw [eval_inclusion]

theorem active_rows_en (z : X → Z → ℝ) (x : X) : en (activeRows z x) ≤ en (z x) :=
  Square.en_embed (⟨Subtype.val,Subtype.val_injective⟩ : Alphabet z ↪ Z) (z x)

theorem active_represents {x : X} {y : Y} (h : Represents g z b m k x y) :
    Represents g (activeRows z) b m k x y := by
  obtain ⟨f,hf,hen,hv⟩ := h
  refine ⟨fun a => f (wordInclusion z k a),hf,(Square.en_embed _ f).trans hen,?_⟩
  intro i
  exact (active_eval z f x i).trans (hv i)

theorem active_fitted (hb : 2 ≤ b) (hw : RangeOK w G) (h : Width b C w z)
    (hz : ∀ x, en (z x) ≤ (b:ℝ)^1150)
    (hf : ∀ x, ∀ y ∈ U x, Represents g z b m k x y) :
    Fitted g (activeRows z) U b m k (C*G) :=
  ⟨h.card hb hw,fun x => (active_rows_en z x).trans (hz x),
    fun x y hy => active_represents (hf x y hy)⟩

variable [Fintype X] [Fintype Y] [Nonempty Y]

theorem rich_active (hb : 2 ≤ b) (hk : 0 < k) (hf : k ≤ b)
    (hw : RangeOK w G) (h : Width b C w z) (hc : C*G ≤ b) (hj : j ≤ b)
    (ht : Counts b j (fun _ => univ) U) (hz : ∀ x, en (z x) ≤ (b:ℝ)^1150)
    (hr : ∀ x, ∀ y ∈ U x, Represents g z b 10 k x y) :
    Angle.Rich (b^1201) g :=
  rich_long hb hk hf hc hj ht (active_fitted hb hw h hz hr)

end LogRank.Grade
