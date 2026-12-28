module

public import LogRank.LiftOrders
public import LogRank.LiftInv

/-! Lists of tested orders for the two recovery theorems. Necessary conditions and full witnesses. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {I : Type} {b t : ℕ} {τ ρ ε a L R : ℝ}

open Grade

theorem covers_range (hk : 1 ≤ k) (hd : 2*k ≤ d) :
    CoversFits (Icc 1 (2*k)) k d (fee k d) := by
  intro X Z _ _ z x f p a L R ε ha hoff hε hl ht hR hr _ hz hn
  dsimp only
  intro _ _ hw
  have hwatch : Watched (fun _ => 1) d z x (quad (-a) (damp Z d L *ᵥ p)) k ε :=
    fun t ht htk => hw t (mem_Icc.mpr ⟨ht,htk⟩)
  have hlow : Low (fun _ => 1) d p := fun w hw => False.elim (hw.not_ge (unit_cap w))
  obtain ⟨g,_,_,hg,hcost⟩ := recover (fun _ => 1) d z x
    (fun _ => ⟨le_rfl,by change 1 ≤ d; omega⟩) (by omega) hlow hk hd hn hz hl
    ht (ha.trans_le hoff) hε R hR hr (-a) (by rw [abs_neg,abs_of_pos ha]; exact hoff) hwatch
  exact ⟨g,hg,hcost⟩

def CoversInverse (T : Finset ℕ) (k : ℕ) (C : ℝ) : Prop :=
  ∀ {X Z : Type} [Fintype Z] (z : X → Z → ℝ) (x : X)
    (p v : Key Z (2*k) → ℝ) (η : ℝ),
    0 < η → η ≤ 1 → en p ≤ 1 → en v ≤ 1 → central v → p (empty Z (2*k)) = 0 →
    DegreeLE p k → Cost (hankel v - Jet.F z x * hankel v) (η^2) →
    (∀ t ∈ T, ∀ H : Op Z (2*k), Moment.Contractive H →
      en (Square.read (Jet.F z x * H) (concat p p) t) ≤ η^2*(1+Angle.mass H)) →
    |p ⬝ᵥ v|^4 ≤ C * η

theorem covers_inverse_range (hk : 1 ≤ k) :
    CoversInverse (Icc 1 (2*k)) k (Fast.radix (2*k) ^ (60*(2*k))) := by
  intro X Z _ z x p v η he _ hp hv hc hz hd hr hw
  exact Fast.inverse (by omega) hp hv hc hz hd (by omega) he (F_contractive z x) hr
    (fun t h₁ h₂ => hw t (mem_Icc.mpr ⟨h₁,h₂⟩))

variable {T : Finset ℕ} {C : ℝ}

theorem CoversInverse.band (h : CoversInverse T k C) (hs : 1 ≤ s)
    (hk : 2*s ≤ k+1) : Hits T s := by
  by_contra hbad
  obtain ⟨ξ,τ,_,_,_,_,_,_,p,v,_,hg⟩ :=
    linear_inverse_obstruction hs hk (zero_lt_one.trans_le (le_max_right C (1:ℝ)))
  let I := Fin (2^(s-1))
  let z := lifted I (2^s) ξ τ
  have hdeg : DegreeLE p k := fun w hw => hg.degree w (lt_of_le_of_lt (by omega) hw)
  apply hg.price.not_ge
  refine le_trans (h z ∅ p v _ hg.accuracy hg.small hg.energy hg.moment hg.symmetric
    hg.empty_coeff hdeg hg.error ?_)
    (mul_le_mul_of_nonneg_right (le_max_left C _) hg.accuracy.le)
  intro t ht H hH
  rcases le_or_gt t s with hl|hl
  · exact (hg.short t hl H hH).le.trans
      (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (Angle.mass_nn H)))
  have hh : s+s < t := lt_of_not_ge fun hle => hbad ⟨t,ht,hl,hle⟩
  have hz : ∀ i, (Jet.F (d := 2*k) z ∅ * H) (empty _ _) i = 0 :=
    fun i => F_empty z ∅ (H.col i)
  rw [read_degree _ hz _ (fun a ha => hg.degree.concat hg.degree a (hh.trans_le ha)),en,
    zero_dotProduct]
  exact mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one (Angle.mass_nn H))

theorem CoversInverse.card (h : CoversInverse T k C) (hk : 2*2^j ≤ k+1) :
    j+1 ≤ T.card :=
  hits_many fun _ hi => h.band (Nat.two_pow_pos _)
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi)).trans hk)

end LogRank.NilTest
