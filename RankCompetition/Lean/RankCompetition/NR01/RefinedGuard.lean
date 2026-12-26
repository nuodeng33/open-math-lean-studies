module

public import RankCompetition.NR01.RefinedBits
public import RankCompetition.NR01.RefinedSize

/-!
One rectangle per Gray digit and two sets of rectangles
for the endpoint checksums, indexed by parity. Two final
rectangles handle the side joining the last and first vertices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RankCompetition.NR01.Refined
variable {m n q t k r : ℕ}

namespace Guard

abbrev Index (t m : ℕ) := Fin t ⊕ (ZMod 2 × ZMod m) ⊕ Bool

variable (g : Gray 2 t) (f : Color t ↪ ZMod q) (C : Symbols m q)

def mark (g : Gray 2 t) (f : Color t ↪ ZMod q) (C : Symbols m q) (i : ℕ) :=
  C.use (f (color (bits g i)))

def chart (g : Gray 2 t) (f : Color t ↪ ZMod q) (C : Symbols m q) (n : ℕ) :
    Family n (Index t m) where
  row i
    | .inl a => i.val+1 < n ∧ a ∉ bits g i.val ∪ bits g (i.val+1)
    | .inr (.inl (p,x)) => i.val+1 < n ∧ x ∉ mark g f C (pick i.val p)
    | .inr (.inr _) => i.val+1 = n
  col j
    | .inl a => a ∈ bits g j.val
    | .inr (.inl (p,x)) => p = j.val ∧ x ∈ mark g f C j.val
    | .inr (.inr _) => j.val + 1 ≠ n ∧ j.val ≠ 0

theorem chart_valid (hn : 3 ≤ n) (i j : Fin n) (a : Index t m)
    (h : (chart g f C n).hits i j a) : slack n i j ≠ 0 := by
  rw [Ne,zero_iff hn]
  intro hij
  rcases a with b|⟨p,x⟩|u
  · change (i.val+1 < n ∧ b ∉ bits g i.val ∪ bits g (i.val+1)) ∧ b ∈ bits g j.val at h
    obtain ⟨⟨hi,he⟩,hw⟩ := h
    apply he
    rw [mem_union]
    rcases hij with hx|hx|hx
    · left; rwa [hx]
    · right; rwa [hx]
    omega
  · change (i.val+1 < n ∧ x ∉ mark g f C (pick i.val p)) ∧
      p = j.val ∧ x ∈ mark g f C j.val at h
    obtain ⟨⟨hi,he⟩,rfl,hw⟩ := h
    apply he
    rcases hij with hx|hx|hx
    · simpa [hx,pick] using hw
    · rw [← hx] at hw ⊢;rwa [right_end]
    omega
  change i.val+1 = n ∧ j.val + 1 ≠ n ∧ j.val ≠ 0 at h
  unfold incident at hij
  omega

theorem chart_double (hn : 3 ≤ n) (ht : n ≤ 2^t) :
    Double (chart g f C n) (slack n) := by
  refine ⟨chart_valid g f C hn,?_⟩
  intro i j h
  have hx : ¬ incident i j := (zero_iff hn _ _).not.mp h
  by_cases hi : i.val+1 < n
  · rcases alternative g (hi.trans_le ht) (j.isLt.trans_le ht)
        (fun e => hx (.inl e.symm)) (fun e => hx (.inr (.inl e.symm))) with hs|he
    · obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hs
      exact ⟨.inl a,.inl b,by simp [hab],
        ⟨⟨hi,(mem_sdiff.mp ha).2⟩,(mem_sdiff.mp ha).1⟩,
        ⟨hi,(mem_sdiff.mp hb).2⟩,(mem_sdiff.mp hb).1⟩
    obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (C.apart (f.injective.ne he))
    exact ⟨.inr (.inl (j.val,u)),.inr (.inl (j.val,v)),by simp [huv],
      ⟨⟨hi,(mem_sdiff.mp hu).2⟩,rfl,(mem_sdiff.mp hu).1⟩,
      ⟨hi,(mem_sdiff.mp hv).2⟩,rfl,(mem_sdiff.mp hv).1⟩
  have hlast : i.val+1 = n ∧ j.val+1 ≠ n ∧ j.val ≠ 0 := by unfold incident at hx;omega
  exact ⟨.inr (.inr false),.inr (.inr true),by simp,hlast,hlast⟩

def count (t : ℕ) := (t+1)*((2*t+1)*(2*t^2+1))

theorem cost (hn : 3 ≤ n) (ht : n ≤ 2^t) (hm : 0 < m)
    (hc : m*count t ≤ m.choose (m/2)) :
    rrcb (slack n) ≤ t + 2*m + 2 := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero (count t) := ⟨by unfold count;positivity⟩
  have he : Fintype.card (Color t) = Fintype.card (ZMod (count t)) := by
    rw [ZMod.card]
    simp [Color,ZMod.card,count]
  let e := Fintype.equivOfCardEq he
  obtain ⟨G⟩ := gray (by decide : 0 < 2) t
  obtain ⟨S⟩ := symbols hc
  simpa [Index,ZMod.card,add_assoc] using upper_of_double (upper n hn).nonneg
    (chart_double G e.toEmbedding S hn ht)

end Guard

end RankCompetition.NR01.Refined
