import KSFinalPgTails

namespace KSFinal
namespace PolarGap

variable {g : ℕ}

/-- These are the two interfaces supplied by the geometric argument:
    a generated object has two vanishing tails, and one indecomposable
    summand furnishes a rank profile whose endpoints recover a map. -/
structure Comparison (R : ℕ) (C : ℕ→Prop) (W : Marks→Prop) : Prop where
  projective : ∀ b,C b → ∃ M,W M ∧ tails M b
  summand : ∀ M,W M → ∃ P : Profile, P.rank≤R ∧ P.delay=43 ∧ P.space=1848 ∧
    (∀ t,clear M t→P.good t) ∧ (∀ u v,endpoints P u v→C (price P 42 u v))

def widths (W : Marks→Prop) := {g | ∃ M,W M ∧ sparse M g}

variable {R : ℕ} {C : ℕ→Prop} {W : Marks→Prop} {b : ℕ}

theorem Comparison.right (c : Comparison R C W) (hg : g∈widths W) :
    ∃ m,C m ∧ m≤limit R g := by
  obtain ⟨M,hM,hs⟩ := hg
  obtain ⟨P,hp,hd,hw,hc,ha⟩ := c.summand M hM
  obtain ⟨u,v,he,hh⟩ := degree (restricted hs hc) hp hd hw
  exact ⟨_,ha _ _ he,hh⟩

theorem Comparison.left (c : Comparison R C W) (hb : C b) :
    43*b+41∈widths W := by
  obtain ⟨M,hM,hh⟩ := c.projective b hb
  exact ⟨M,hM,sparse_of_tails hh⟩

theorem Comparison.minima (c : Comparison R C W) (hb : IsLeast {m | C m} b)
    (hg : IsLeast (widths W) g) : g≤43*b+41 ∧ b≤limit R g := by
  obtain ⟨m,hm,hh⟩ := c.right hg.1
  exact ⟨hg.2 (c.left hb.1),(hb.2 hm).trans hh⟩

theorem Comparison.obstruction (c : Comparison R C W) (hn : ∀ m,C m→limit R g<m)
    {M : Marks} (hM : W M) :
    ∃ t : ℤ,∀ u,t≤u→u≤t+g→∃ i : ℕ,0 < i ∧ i<42 ∧ M i (u-i) := by
  obtain ⟨P,hp,hd,hw,hc,ha⟩ := c.summand M hM
  obtain ⟨t,ht⟩ := failure hp hd hw (fun u v he => hn _ (ha u v he))
  refine ⟨t,fun u hu hh => ?_⟩
  have hz : ¬clear M u := fun hk => ht u hu hh (hc u hk)
  unfold clear at hz
  push Not at hz
  exact hz

end PolarGap
end KSFinal
