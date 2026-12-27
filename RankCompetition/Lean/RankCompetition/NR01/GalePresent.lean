module

public import RankCompetition.NR01.GaleSelect
public import RankCompetition.NR01.GaleMarked

/-!
For every original polygon label, all sufficiently late perturbations have an incident vertex whose support contains a representative of the original label.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Odd.Slice Filter Topology

variable {V W : Submodule ℝ E} {x y u v c b z : E}

variable {n : ℕ} [NeZero n] (p : Pair n 9)

def Holds (V W : Submodule ℝ E) (u v b c : E) (j : Fin n) (w : E) (s : ℝ) :=
  ∃ t : Points (tangent V u) b,
    weight w t.val ≤ s ∧ Labeled p j (support t.val) ∧
      ∃ s : Points (tangent W v) c, Disjoint (support t.val) (support s.val)

variable {A B : ℕ → E ≃ₗ[ℝ] E}

theorem eventual_mark (hn : 3 ≤ n) (hp : Perp p.space ≤ p.flip.space)
    (hA : ∀ z, Tendsto (fun m => A m z) atTop (𝓝 z)) (j : Fin n) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, Dual (A m) (B m) →
      General (p.space.map (A m).toLinearMap) →
      ∀ u b c : E, Anchor (p.space.map (A m).toLinearMap) (B m p.flip.base) b →
        Anchor (p.flip.space.map (B m).toLinearMap) u c →
        Holds p (p.space.map (A m).toLinearMap) (p.flip.space.map (B m).toLinearMap)
          (B m p.flip.base) u b c j (B m (activeCost p j)) (t m) := by
  let w := p.flip.base
  let d := activeCost p j
  have hw : 0 < weight w (p.H j) := marker_weight p hn j
  obtain ⟨r,hr,he⟩ := coefficients hA p.base_pos (p.h_nn j)
  let z (m : ℕ) := p.H j + r m • p.base
  let t (m : ℕ) := (weight w (z m))⁻¹ * weight d (z m)
  have hz : Tendsto z atTop (𝓝 (p.H j)) := by
    simpa [z] using (tendsto_const_nhds (x:=p.H j) (f:=atTop)).add
      (hr.smul (tendsto_const_nhds (x:=p.base)))
  have ht : Tendsto t atTop (𝓝 0) := by
    have h₁ := tends_weight (x:=w) tendsto_const_nhds hz
    have h₂ := tends_weight (x:=d) tendsto_const_nhds hz
    rw [show weight d (p.H j) = 0 from activeCost_zero p j] at h₂
    simpa only [mul_zero,t] using (h₁.inv₀ hw.ne').mul h₂
  refine ⟨t,ht,?_⟩
  filter_upwards [eventual_transfer p.space w d hA ht,
    eventually_pos (F:=A) (hA p.base) p.base_pos] with m h₁ h₂
  intro hd hg u b c hb hc
  obtain ⟨k,hk⟩ := activeCost_some p j hn
  have hmem : z m ∈ p.space := p.space.add_mem (p.H_mem j) (p.space.smul_mem _ p.base_mem)
  obtain ⟨a,hq,hcost,hs⟩ := selected hd hp p.flip.base_mem (activeCost_mem p j) hb hg hc
    ⟨p.H j,p.H_mem j,hw.ne',activeCost_zero p j⟩ ⟨p.H k,p.H_mem k,hk.ne'⟩ hmem
    ((he m).2 h₂)
  exact ⟨a,hcost,from_shadow p hn (h₁ _ hs),hq⟩

end RankCompetition.NR01.Gale.Flag
