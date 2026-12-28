module

public import StructureCompetition.PencilSelection.PairIndependence

/-!
# Exact monic normalization along a convergent joint sequence

PAIR-OBSTRUCTION.md §1. No truncation takes place. The normalized
pair still belongs to its actual readout space, and the two scalar
normalizers tend to one at the prescribed monic limit.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {F G f g : ℝ[X]} {p q : ℕ → ℝ[X]} {n : ℕ}

theorem CoeffLimit.monicAt (h : CoeffLimit p f) (hm : f.Monic) (hd : f.natDegree = n) :
    CoeffLimit (fun j => monicAt n (p j)) f := by
  have ht : f.coeff n = 1 := hd ▸ hm.coeff_natDegree
  have he := h.C_mul ((h n).inv₀ (ht.trans_ne one_ne_zero))
  rw [ht,inv_one,map_one,one_mul] at he
  exact he

theorem CoeffLimit.head (hf : CoeffLimit p f) (hg : CoeffLimit q g) :
    Tendsto (fun n => headMinor (p n) (q n)) atTop (𝓝 (headMinor f g)) :=
  ((hf 24).mul (hg 20)).sub ((hf 20).mul (hg 24))

theorem CoeffLimit.erase (hf : CoeffLimit p f) (hg : CoeffLimit q g)
    (hs : StandardPair f g) : CoeffLimit (fun n => eraseHead (p n) (q n)) g := by
  have hx := hg.sub ((hf.monicAt hs.first hs.deg1).C_mul (hg 24))
  rw [coeff_eq_zero_of_natDegree_lt (hs.deg2.trans_lt (by decide : 20 < 24)),
    map_zero,zero_mul,sub_zero] at hx
  exact hx

theorem JointLimit.standard (h : JointLimit F G) (hs : StandardPair F G) :
    ∃ f g : ℕ → ℝ[X], CoeffLimit f F ∧ CoeffLimit g G ∧
      ∀ᶠ n in atTop, StandardPair (f n) (g n) ∧ Joint24 (f n) (g n) := by
  obtain ⟨p,q,hp,hq,he⟩ := h
  have hm : F.coeff 24 = 1 := hs.deg1 ▸ hs.first.coeff_natDegree
  refine ⟨_,_,hp.monicAt hs.first hs.deg1,(hp.erase hq hs).monicAt hs.second hs.deg2,?_⟩
  filter_upwards [he,(hp.head hq).eventually_ne (hs.minor.trans_ne one_ne_zero),
    (hp 24).eventually_ne (hm.trans_ne one_ne_zero)] with n hn ht hu
  obtain ⟨df,dg,V,hV,hf,hg⟩ := hn
  obtain ⟨_,hs,h₁,h₂⟩ := reduced_pair hV hf hg ht df dg hu
  exact ⟨hs,hs.deg1.le,hs.deg2.trans_le (by decide),V,hV,h₁,h₂⟩

theorem Joint24.trace (h : Joint24 f g) (hs : StandardPair f g) :
    ∃ (V : Reg) (A : SixPair V), f ∈ A.output ∧ g ∈ A.output ∧ A.output = pairSpan V f g := by
  obtain ⟨df,dg,W,hW,hf,hg⟩ := h
  obtain ⟨V,A,rfl,he⟩ := pair_trace hW hf hg (hs.minor.trans_ne one_ne_zero) df dg
  exact ⟨V,A,hf,hg,he⟩

theorem positive_pair_of_standard {P : Prefix} (hs : StandardPair F G)
    (h : ∀ v ∈ P.V, ∀ w ∈ P.V, ∀ p q : ℕ → ℝ[X],
      CoeffLimit p (F+v) → CoeffLimit q (G+w) →
      (∀ᶠ n in atTop, StandardPair (p n) (q n) ∧ Joint24 (p n) (q n)) → False)
    (hf : f ∈ P.plane F G) (hg : g ∈ P.plane F G) (hi : IndependentMod P.V f g) :
    0 < rho24 f g := by
  refine positive_pair_of_shifts hs ?_ hf hg hi
  intro v hv w hw hl
  obtain ⟨p,q,hp,hq,he⟩ := hl.standard (hs.old hv hw)
  exact h v hv w hw p q hp hq he

end
end StructureCompetition.PencilSelection
