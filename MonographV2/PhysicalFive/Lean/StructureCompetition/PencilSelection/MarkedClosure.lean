module

public import StructureCompetition.PencilSelection.MarkedOutput

/-!
# Inclusion in the closure of the two-position chart

PAIR-OBSTRUCTION.md §5. The lower mark perturbation tends to
the original lower factor. The companion upper correction tends
to zero. Hence the actual translated output with its same old
readout is a limit of two-position outputs.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {F G z D : ℝ[X]} {s a : ℝ}

theorem marked_lift_limit (hs : StandardPair F G)
    (hz : z ∈ P.V) (ha : a ≠ 0) (t s : ℝ) (D : ℝ[X])
    (h : ∀ e : ℝ, e ≠ 0 → (liftSecond G D e).coeff 20 ≠ 0 →
      MarkedOutput (taylor t (C a*(liftFirst F D s e*liftSecond G D e)+z))) :
    coefficients (taylor t (C a*(F*G)+z)) ∈ closure markedImage := by
  let eps (n : ℕ) := 1/((n:ℝ)+1)
  have he : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd := (limit_const D).C_mul he
  rw [map_zero,zero_mul] at hd
  have hf : CoeffLimit (fun n => liftFirst F D s (eps n)) F := by
    have h₁ := (limit_const F).sub (hd.C_mul (tendsto_const_nhds (x := s)))
    rw [mul_zero,sub_zero] at h₁
    exact h₁
  have hg : CoeffLimit (fun n => liftSecond G D (eps n)) G := by
    have h₂ := (limit_const G).add hd
    rw [add_zero] at h₂
    exact h₂
  let out := fun n => C a*(liftFirst F D s (eps n)*liftSecond G D (eps n))+z
  have hc : CoeffLimit out (C a*(F*G)+z) :=
    ((hf.mul hg).C_mul tendsto_const_nhds).add (limit_const z)
  have hm : ∀ᶠ n in atTop, MarkedOutput (taylor t (out n)) := by
    filter_upwards [(hg 20).eventually_ne (hs.topG.trans_ne one_ne_zero)] with n hn
    exact h _ (by unfold eps; positivity) hn
  have hb : ∀ᶠ n in atTop, (out n).natDegree ≤ 44 := by
    filter_upwards [hm] with n hn
    exact ((natDegree_taylor (out n) t).symm.trans hn.actual.1).le
  have ht := hc.translate (tendsto_const_nhds (x := t))
    (hs.product_degree ha (bounded_V P _ hz)).le hb
  exact mem_closure_of_tendsto ht.pack (hm.mono fun n hn => ⟨_,hn,rfl⟩)

theorem ChartPair.limit (h : ChartPair P F G) (hs : StandardPair F G)
    (hz : z ∈ P.V) (ha : a ≠ 0) (t : ℝ) :
    coefficients (taylor t (C a*(F*G)+z)) ∈ closure markedImage := by
  rcases h with hm|⟨⟨s,hs'⟩,h⟩
  · exact subset_closure (show _ ∈ markedImage from ⟨_,⟨P,F,G,z,a,t,hs,hm,hz,ha,rfl⟩,rfl⟩)
  obtain ⟨p,hp,q,hq,hm,hn,hr⟩ := hs'
  obtain ⟨u,hu,v,hv,ht,hd,hg⟩ := h
  refine marked_lift_limit hs hz ha t s (u*P.T-p*q) (fun e he hk => ?_)
  exact marked_of_lift hs (lift_drop hp hq hu hm hn ht) hk hz ha t
    (lifted_marks hp hq hm hn hr hu hv ht hd hg rfl he hk)

theorem ordinary_in_marked_closure : ordinaryImage ⊆ closure markedImage := by
  rintro _ ⟨p,⟨F,G,z,a,t,hs,hc,ho,hz,ha,rfl⟩,rfl⟩
  obtain ⟨P,hp,hm⟩ := ho.chart hs hc
  exact hm.limit hs (by rwa [hp]) ha t

theorem marked_nonempty : markedImage.Nonempty := by
  obtain ⟨x,hx⟩ := ordinary_nonempty
  by_contra he
  have h := ordinary_in_marked_closure hx
  rw [Set.not_nonempty_iff_eq_empty.mp he,closure_empty] at h
  exact h

end
end StructureCompetition.PencilSelection
