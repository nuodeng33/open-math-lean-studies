module

public import MAISO2Mean
public import MAISO2LogTransfer

@[expose] public section

/-! The strict lower branch of Theorem 3. Signed moment transport on
the two legal near-segments forces a loss gap for every finite N. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}

open scoped ENat

theorem low_deficit (hb : 0 < B) (hu : B < 1) (hd : 0 < δ) (hlt : δ < cut B) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∃ J : ℕ, 0 < J ∧
      ∀ ζ ∈ Ico (0:ℝ) (1/2), ∀ n : ℕ,
      deficitLaw m (R (experiment (interval B) guess δ) ζ n-F (interval B) guess δ) ζ J n := by
  let x := B-width B δ
  obtain ⟨hx,hp,r,hr,hrd,hg⟩ := low_margin hb hd hlt
  change x < B at hx
  change 0 < x+B at hp
  change -x*B ≤ r*(B-x) at hg
  obtain ⟨J,hJ,π,σ,τ,ht⟩ := bridge (x:=x) (y:=B)
    (abs_le.mpr ⟨by linarith,by linarith⟩) (by rw [abs_of_pos hb]; exact hu.le)
    hx.le hp.le (width_sharp hb hd.le).2.2 hd.le hr hrd hg
  refine ⟨(x+B)/4,by linarith,by linarith,J,hJ,?_⟩
  intro ζ hz n k hk
  let S := experiment (interval B) guess δ
  let f := F (interval B) guess δ
  have hf : f = (B-x)/4 := by unfold f x; rw [floor_eq hb hu.le hd.le]; ring
  let U := {t : ℝ | (x+B)/4 ≤ noiseTail J k n ζ + growth J ^ k * (t-f)}
  have hc : IsClosed U := isClosed_le continuous_const (by fun_prop)
  have hnc : R S ζ n ∈ closure (ceilings S ζ n) :=
    csInf_mem_closure (ceil_nonempty S ζ n) (ceil_bdd (possible (interval_active hb.le) guess hd.le) hz n)
  suffices ceilings S ζ n ⊆ U from closure_minimal this hc hnc
  rintro t ⟨g,hg',hr'⟩
  have he : 0 ≤ t-f := sub_nonneg.mpr (((guess_limit hb.le hd.le).2 ζ hz).1 n |>.trans
    (csInf_le (ceil_bdd (possible (interval_active hb.le) guess hd.le) hz n) ⟨g,hg',hr'⟩))
  have hl := hg'.propagate () nullCoord π τ hJ hk (m:=(x+B)/4+1/2) he
    (fun u hu' hut => (pair_mean hg' hz (ht u hu' hut).1 ⟨by linarith,hx.le⟩
      ⟨by linarith,le_rfl⟩ hu.le hr').trans (by rw [hf]))
  have hr'' := hg'.propagate () nullCoord σ τ hJ hk (m:=(-B+ -x)/4+1/2) he
    (fun u hu' hut => (pair_mean hg' hz (ht u hu' hut).2 ⟨le_rfl,by linarith⟩
      ⟨by linarith,by linarith⟩ hu.le hr').trans (by rw [hf]; linarith))
  change (x+B)/4 ≤ noiseTail J k n ζ + growth J ^ k * (t-f)
  linarith only [(abs_le.mp hl).1,(abs_le.mp hr'').2]

theorem phase_small_lower (hb : 0 < B) (hu : B < 1) (hd : 0 < δ) (hlt : δ < cut B) :
    let f := F (interval B) guess δ
    (∀ ζ ∈ Ico (0:ℝ) (1/2), sampleCount B f δ ζ = ⊤ ∧
      ∀ n : ℕ, f < R (experiment (interval B) guess δ) ζ n) ∧
    ∃ u c : ℝ, 0 < u ∧ 0 < c ∧ ∀ γ ≤ u, ∀ ζ ∈ Ico (0:ℝ) (1/2), ∀ n : ℕ,
      R (experiment (interval B) guess δ) ζ n ≤ f+γ →
      c*Real.log (1/γ)/(1-2*ζ)^2 ≤ (n:ℝ) := by
  obtain ⟨m,hm,hm',J,hJ,hD⟩ := low_deficit hb hu hd hlt
  constructor
  · intro ζ hz
    have h (n : ℕ) := sub_pos.mp (deficit_strict hm hm' (hD ζ hz n))
    refine ⟨?_,h⟩
    unfold sampleCount
    convert (sInf_empty : sInf (∅ : Set ℕ∞) = ⊤) using 1
    apply congrArg sInf
    rw [Set.eq_empty_iff_forall_notMem]
    rintro a ⟨n,hn,_⟩
    exact (h n).not_ge hn
  · obtain ⟨u,c,hu',hc,he⟩ := deficit_rate hm hm' hJ
    refine ⟨u,c,hu',hc,?_⟩
    intro γ hγ ζ hz n hn
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith [hz.2] : 0 < 1-2*ζ))).mpr
    apply he γ hγ ζ n
    intro k hk
    exact (hD ζ hz n k hk).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (zero_le_one.trans (growth_one J)) k)) _)

#print axioms low_deficit
#print axioms phase_small_lower

end
end MAIS.O2.Scalar
