import O4V2Dimension

/-! Coordinate-by-coordinate recovery at the true selected loss.
Retain R as a slackened residual and enlarge the prefactor to R+1.
Paired residuals fix all earlier coordinates. -/
open scoped BigOperators Classical Topology
open Set Filter
namespace MAIS.O4.V2.Recover
noncomputable section
variable {ι : Type} {d : ℕ}
def fixes (e : ι ≃ Fin d) (k : ℕ) (x z : ι → ℝ) := ∀ j, (e j).val < k → z j = x j

theorem successive (e : ι ≃ Fin d) {S : Set (ι → ℝ)} (hs : IsCompact S) (hne : S.Nonempty)
    (k : ℕ) (hk : k ≤ d) : ∃ x ∈ S, ∀ i, (e i).val < k → ∀ z ∈ S,
      fixes e (e i).val x z → x i ≤ z i := by
  induction k with
  | zero =>
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,hx,fun i h => ((Nat.not_lt_zero _) h).elim⟩
  | succ k ih =>
    obtain ⟨x,hx,h⟩ := ih (by omega)
    let j := e.symm ⟨k,hk⟩
    have hj : e j = ⟨k,hk⟩ := e.apply_symm_apply _
    have hclosed : IsClosed {z | fixes e k x z} := by
      simp only [fixes,Set.setOf_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const
    obtain ⟨v,⟨hv,he⟩,hmin⟩ := (hs.inter_right hclosed).exists_isMinOn (show
      (S ∩ {z | fixes e k x z}).Nonempty from ⟨x,hx,fun _ _ => rfl⟩) (continuous_apply j).continuousOn
    refine ⟨v,hv,?_⟩
    intro i hi z hz hfix
    have hpre := fun a (ha : (e a).val < (e i).val) => (hfix a ha).trans (he a (by omega))
    by_cases hlt : (e i).val < k
    · rw [he i hlt]
      exact h i hlt z hz hpre
    · have heq : i = j := e.injective (by rw [hj]; apply Fin.ext; simp; omega)
      subst i
      rw [hj] at hpre
      exact hmin (show z ∈ S ∩ {z | fixes e k x z} from ⟨hz,hpre⟩)

open Physical QR Rank O4FirstCap
variable {n m : ℕ} {q h y : ℝ}
abbrev V (n m : ℕ) := Coord n m → ℝ
def bulk (q : ℝ) (x : V n m) := 1 + R q (ofChart x)
def physical (n m : ℕ) (q h y : ℝ) : Set (V n m) :=
  {x | 0 ≤ R q (ofChart x)} ∩ {x | ∀ z, 0 ≤ F h z (ofChart x)} ∩
    {x | objective (1-q) (ofChart x) ≤ y}

theorem comp (hq : 0 < q) (hu : q < 1) : IsCompact (physical n m q h y) := by
  refine ((ball hq).inter_right ?_).inter_right
    (isClosed_le ((objective_continuous n m (by linarith) (by linarith)).comp ofC) continuous_const)
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun z => isClosed_le continuous_const ((FC h z).comp ofC)

theorem big (hq : 0 < q) : IsCompact {x : V n m | 0 ≤ bulk q x} := by
  refine (ball (n:=n) (m:=m) (half_pos hq)).of_isClosed_subset
    (isClosed_le continuous_const (continuous_const.add ((RC q).comp ofC))) ?_
  intro x hx
  change 0 ≤ 1 + R q (ofChart x) at hx
  change 0 ≤ R _ _
  unfold R radius at *
  linarith [show 0 ≤ (m:ℝ) * (1+16*m/3)^2 by positivity, Nat.cast_nonneg (α:=ℝ) m]

theorem lifted (p : Params n m) (r : Fin n) (hr : 0 ≤ R q p) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 ≤ R q (tilt p r δ)+δ := by
  let C := fun δ : ℝ => -(q^2) * ∑ j, (2*p.1 r j + δ^2)
  have hc : Continuous (fun δ => 1+δ*C δ) := by unfold C; fun_prop
  have he : ∀ᶠ δ in 𝓝 (0:ℝ), 0 < 1+δ*C δ := hc.continuousAt.eventually (lt_mem_nhds (by simp))
  filter_upwards [eventually_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with δ hd hδ
  have hs (i : Fin m) : (∑ u, ((tilt p r δ).1 u i)^2) =
      (∑ u, (p.1 u i)^2) + δ^2*(2*p.1 r i+δ^2) := by
    have hv (u : Fin n) : ((tilt p r δ).1 u i)^2 =
        (p.1 u i)^2 + if u=r then δ^2*(2*p.1 r i+δ^2) else 0 := by
      by_cases e : u=r
      · subst u; simp [tilt]; ring
      · simp [tilt,e]
    simp_rw [hv,Finset.sum_add_distrib]; simp
  refine (add_nonneg hr (mul_pos hd hδ).le).trans_eq ?_
  simp only [R,radius,C,Matrix.of_apply,hs,Finset.sum_add_distrib,← Finset.mul_sum]
  change _ = _ - _ * (_ + ∑ i, (p.2 i)^2) + _
  ring

abbrev Idx (n m : ℕ) := Edge m ⊕ (Unit ⊕ (Coord n m × Bool ⊕ Unit))
def residual (q h : ℝ) (e : Coord n m ≃ Fin d) (i : Coord n m) (x : V n m) (a : ℝ) :
    Idx n m → V n m → ℝ
  | .inl z, w => F h z (ofChart w)
  | .inr (.inl _), w => R q (ofChart w)
  | .inr (.inr (.inl (j,s))), w =>
      if (e j).val < (e i).val then Witness.sign s * (x j-w j) else 0
  | .inr (.inr (.inr _)), w => a - w i

variable (e : Coord n m ≃ Fin d) (i : Coord n m) (x : V n m) (a : ℝ)

theorem cont (z : Idx n m) : Continuous (residual q h e i x a z) := by
  rcases z with z | (_| (⟨j,s⟩ | _))
  · exact (FC h z).comp ofC
  · exact (RC q).comp ofC
  · change Continuous (fun w : V n m => if (e j).val < (e i).val then Witness.sign s * (x j - w j) else 0)
    by_cases hl : (e j).val < (e i).val <;> simp only [hl,↓reduceIte] <;> fun_prop
  · exact continuous_const.sub (continuous_apply _)

theorem prop (w : V n m) : (∀ z, 0 ≤ residual q h e i x a z w) ↔
    (∀ z, 0 ≤ F h z (ofChart w)) ∧ 0 ≤ R q (ofChart w) ∧ fixes e (e i).val x w ∧ w i ≤ a := by
  constructor
  · intro hv
    refine ⟨fun z => hv (.inl z),hv (.inr (.inl ())),?_,sub_nonneg.mp (hv (.inr (.inr (.inr ()))))⟩
    intro j hj
    have hf := hv (.inr (.inr (.inl (j,false))))
    have ht := hv (.inr (.inr (.inl (j,true))))
    simp [residual,hj,Witness.sign] at hf ht
    linarith
  · rintro ⟨hf,hr,he,hb⟩ (z|(_|(⟨j,s⟩|_)))
    · exact hf z
    · exact hr
    · simp only [residual]; split
      · next hj => rw [he j hj,sub_self,mul_zero]
      · exact le_rfl
    · exact sub_nonneg.mpr hb
theorem follows (p : Params n m) (r : Fin n) (hw : ∀ z, 0 ≤ residual q h e i x a z (toChart p))
    (hu : ∀ δ, upper (tilt p r δ)) : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z,
    0 ≤ residual q h e i x a z (toChart (tilt p r δ)) + δ := by
  have hp : upper p := by simpa only [tilt_zero] using hu 0
  obtain ⟨hf,hr,he,hb⟩ := (prop e i x a _).mp hw
  rw [of_to hp] at hf hr
  have hlt : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 1 :=
    (gt_mem_nhds zero_lt_one : ∀ᶠ δ in 𝓝 (0:ℝ), δ < 1).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, hlt,slack p r hf,lifted p r hr] with δ hd hu' hs ht
  change 0 < δ at hd
  have hd' : δ^2 ≤ δ := by nlinarith
  have hc (j : Coord n m) : toChart p j ≤ toChart (tilt p r δ) j ∧
      toChart (tilt p r δ) j ≤ toChart p j + δ := by
    rcases j with ⟨⟨u,v⟩,h⟩|j
    · simp only [toChart,Sum.elim_inl,tilt]
      split <;> constructor <;> nlinarith
    · simp only [toChart,Sum.elim_inr,tilt]; constructor <;> linarith
  rintro (z|(_|(⟨j,s⟩|_)))
  · simpa only [residual,of_to (hu _)] using hs z
  · simpa only [residual,of_to (hu _)] using ht
  · simp only [residual]
    split
    · next h => cases s <;> simp only [Witness.sign,Bool.false_eq_true,↓reduceIte] <;> linarith [he j h,(hc j).1,(hc j).2]
    · linarith
  · simp only [residual]; linarith [(hc i).2]

def bound (e : Coord n m ≃ Fin d) (i : Coord n m) (x : V n m) (q h y a : ℝ) :=
  ∃ w ∈ physical n m q h y, fixes e (e i).val x w ∧ w i ≤ a

def strict (e : Coord n m ≃ Fin d) (i : Coord n m) (x : V n m) (q h y a δ : ℝ) :=
  Witness.M (bulk q) (D ∘ ofChart) (objective (1-q) ∘ ofChart)
    (J ∘ ofChart) (residual q h e i x a) y (T m) δ

theorem limit (hn : 0 < n) (hq : 0 < q) (hq' : q < 1) :
    bound e i x q h y a ↔ ∀ᶠ δ in 𝓝[>] (0:ℝ), strict e i x q h y a δ := by
  have hs := sub_nonneg.mpr hq'.le
  have hu := sub_le_self (1:ℝ) hq.le
  have hc := (objective_continuous n m hs hu).comp ofC
  have hb : Continuous (bulk (n:=n) (m:=m) q) := continuous_const.add ((RC q).comp ofC)
  have hw {δ : ℝ} (hd : 0 < δ) := Witness.signedMax _ _ _ _ (residual q h e i x a) y (T m)
    hb (DC.comp ofC) hc (JC.comp ofC) (cont e i x a) (fun x => JN (ofChart x)) (big hq) hd
  constructor
  · rintro ⟨w,⟨⟨hr,hf⟩,hl⟩,he,hv⟩
    let p := ofChart w
    let r : Fin n := ⟨0,hn⟩
    have hp : upper p := by
      intro u j hj
      simp [p,ofChart,hj.not_ge]
    have hpath (δ : ℝ) : upper (tilt p r δ) := by
      intro u j hji
      have hi : u ≠ r := by intro hr'; subst u; simp [r] at hji
      simp [tilt,hi,hp u j hji]
    have heq : ofChart ∘ (toChart ∘ tilt p r) = tilt p r := funext fun δ => of_to (hpath δ)
    have ha := Witness.fromPath (bulk q) (D ∘ ofChart) (objective (1-q) ∘ ofChart)
      (J ∘ ofChart) (residual q h e i x a) y (T m) hb (JC.comp ofC)
      (toChart ∘ tilt p r) (toC.comp (tilt_cont p r))
    have hc' : 0 ≤ R q (ofChart w) := hr
    have hw' : ∀ᶠ δ in 𝓝[>] (0:ℝ), Witness.W (bulk q) (D ∘ ofChart)
        (objective (1-q) ∘ ofChart) (J ∘ ofChart) (residual q h e i x a) y (T m) δ := by
      apply ha
      · simp only [bulk,Function.comp_apply,tilt_zero,p,to_of]; linarith
      · rw [Function.comp_assoc,heq]; exact axis p r
      · apply follows e i x a p r _ hpath
        rw [show toChart p = w from to_of w]
        exact (prop e i x a w).mpr ⟨hf,hr,he,hv⟩
      · simpa only [Function.comp_apply,of_to (hpath _)] using risk p r hs hu (y:=y) hl
    filter_upwards [eventually_mem_nhdsWithin,hw'] with δ hd hv'
    exact (hw hd).mp hv'
  · intro he
    have hz : ∀ᶠ δ in 𝓝[>] (0:ℝ), Witness.W (bulk q) (D ∘ ofChart)
        (objective (1-q) ∘ ofChart) (J ∘ ofChart) (residual q h e i x a) y (T m) δ := by
      filter_upwards [eventually_mem_nhdsWithin,he] with δ hd hh
      exact (hw hd).mpr hh
    obtain ⟨w,_,hres,hl⟩ := Witness.limits _ _ _ _ _ y (T m) hb
      (DC.comp ofC) hc (JC.comp ofC) (cont e i x a) (fun x => JN (ofChart x)) (big hq) hz.frequently
    obtain ⟨hf,hr,he,hb⟩ := (prop e i x a w).mp hres
    exact ⟨w,⟨⟨hr,hf⟩,hl⟩,he,hb⟩

theorem recover (hn : 0 < n) (hm : n ≤ m) (hq : 0 < q) (hq' : q < 1) (hh : h ∈ Icc (0:ℝ) 1) :
    let L := frontier m n (1-q) (Real.sqrt h)
    ∃ w : V n m, optimum (n:=n) (m:=m) (1-q) (Real.sqrt h) (ofChart w).1 (ofChart w).2 ∧
      ∀ i : Coord n m, IsLeast {a : ℝ | ∀ᶠ δ in 𝓝[>] (0:ℝ), strict e i w q h L a δ} (w i) := by
  intro L
  have hr : Real.sqrt h ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hh.2⟩
  obtain ⟨p,up,⟨hg,he⟩,hb⟩ := margin hm hq hq' ⟨Real.sqrt_nonneg h,hr⟩
  have hex : (physical n m q h L).Nonempty := by
    refine ⟨toChart p,?_⟩
    simp only [physical,Set.mem_inter_iff,Set.mem_setOf_eq,of_to up]
    exact ⟨⟨zero_le_one.trans hb,(F_iff p hh.1).mpr hg⟩,he.le⟩
  obtain ⟨w,hw,hmin⟩ := successive e (comp hq hq') hex d le_rfl
  have hg' := (F_iff (ofChart w) hh.1).mp hw.1.2
  refine ⟨w,⟨hg',le_antisymm hw.2 (cap_lower hg' _)⟩,fun j => ?_⟩
  simp_rw [← limit e j w _ hn hq hq']
  refine ⟨⟨w,hw,fun _ _ => rfl,le_rfl⟩,?_⟩
  rintro u ⟨z,hz,hf,hu⟩
  exact (hmin j (e j).isLt z hz hf).trans hu

#print axioms successive
#print axioms limit
#print axioms recover
end
end MAIS.O4.V2.Recover
