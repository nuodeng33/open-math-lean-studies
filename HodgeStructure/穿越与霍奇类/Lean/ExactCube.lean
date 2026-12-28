import Passage
set_option autoImplicit false
open scoped unitInterval Topology
open Passage Filter
noncomputable section
namespace ExactCube

/-! All coordinates of a policy may depend on the entire input.
A successful policy must solve all coordinates, not one of them. -/

abbrev Box (d : ℕ) := Fin d → I
abbrev Pattern (d : ℕ) := Fin d → Bool
variable {d : ℕ}

structure Policy (d : ℕ) where
  x : Fin d → I × Box d → ℝ
  y : Fin d → I × Box d → ℝ
  hx : ∀ j, Continuous (x j)
  hy : ∀ j, Continuous (y j)
  xl : ∀ j s, x j (0,s) = -1
  xr : ∀ j s, x j (1,s) = 1
  yl : ∀ j s, y j (0,s) = 0
  yr : ∀ j s, y j (1,s) = 0

def val (P : Policy d) (p : Box d) (j : Fin d) (t : I) :=
  F (tilt (p j)) (P.x j (t,p)) (P.y j (t,p))

def Good (P : Policy d) (p : Box d) (B : ℝ) := ∀ j t, val P p j t ≤ B

def Holds {α : Type} (M : α → Policy d) (B : ℝ) :=
  ∀ p : Box d, ∃ i, Good (M i) p B

def base : I := ⟨1/2,by constructor <;> norm_num⟩

def bit (a : Bool) : I := if a then 1 else 0

def cone (s : Pattern d) (u : I) : Box d :=
  fun j => Set.Icc.convexComb base (bit (s j)) u

def line (p q : Box d) (s : I) : Box d :=
  fun j => Set.Icc.convexComb (p j) (q j) s

theorem cone_continuous (s : Pattern d) : Continuous (cone s) :=
  continuous_pi fun _ => Set.Icc.continuous_convexComb _ _

theorem line_continuous (p q : Box d) : Continuous (line p q) :=
  continuous_pi fun _ => Set.Icc.continuous_convexComb _ _

theorem line_cone (v w : Pattern d) :
    Continuous (fun a : I × I × I => line (cone v a.1) (cone w a.1) a.2.2) := by
  apply continuous_pi
  intro j
  exact Set.Icc.continuous_convexComb_prod.comp
    (((continuous_apply j).comp ((cone_continuous v).comp continuous_fst)).prodMk
      (((continuous_apply j).comp ((cone_continuous w).comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_snd)))

@[simp] theorem line_left (p q : Box d) : line p q 0 = p := by
  funext j; simp [line]

@[simp] theorem line_right (p q : Box d) : line p q 1 = q := by
  funext j; simp [line]

@[simp] theorem same_origin (s : Pattern d) : cone s 0 = fun _ => base := by
  funext j; simp [cone]

theorem forced_up {e y : ℝ} (he : e < 0) (h : F e 0 y ≤ 3/4) : 0 < y := by
  by_contra! h₁
  rcases h₁.eq_or_lt with h₁|h₁
  · subst y; unfold F at h; norm_num at h
  · have hg : 0 < e*y^3 :=
      mul_pos_of_neg_of_neg he (by
        rw [pow_succ]
        exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h₁.ne) h₁)
    unfold F at h
    linarith only [h,hg,sq_nonneg (y^2-1/2)]

theorem forced_down {e y : ℝ} (he : 0 < e) (h : F e 0 y ≤ 3/4) : y < 0 := by
  have h' : F (-e) 0 (-y) ≤ 3/4 := by rw [reflection,neg_neg]; exact h
  exact neg_pos.mp (forced_up (neg_neg_of_pos he) h')

theorem through_origin (P : Policy d) (p q : Box d) (j : Fin d)
    (hp : ∀ t, P.x j (t,p) = 0 → 0 < P.y j (t,p))
    (hq : ∀ t, P.x j (t,q) = 0 → P.y j (t,q) < 0) :
    ∃ a : I × I, P.x j (a.1,line p q a.2) = 0 ∧ P.y j (a.1,line p q a.2) = 0 := by
  let f : I × I → ℂ := fun a => ↑(P.x j (a.1,line p q a.2)) +
    ↑(P.y j (a.1,line p q a.2)) * Complex.I
  have h : Continuous fun a : I × I => (a.1,line p q a.2) :=
    continuous_fst.prodMk ((line_continuous p q).comp continuous_snd)
  have hf : Continuous f := (Complex.continuous_ofReal.comp ((P.hx j).comp h)).add
    ((Complex.continuous_ofReal.comp ((P.hy j).comp h)).mul continuous_const)
  have hl : ∀ s, f (0,s) = -1 := by intro s; simp [f,P.xl,P.yl]
  have hr : ∀ s, f (1,s) = 1 := by intro s; simp [f,P.xr,P.yr]
  obtain ⟨a,ha⟩ := must_meet_zero f hf hl hr
    (fun t => by simpa [f] using hp t) (fun t => by simpa [f] using hq t)
  exact ⟨a,by simpa [f] using congrArg Complex.re ha,
    by simpa [f] using congrArg Complex.im ha⟩

theorem opposite (P : Policy d) (v w : Pattern d) (j : Fin d) (hv : v j = false)
    (hw : w j = true) (u : I) (hu : u ≠ 0) (hv' : Good P (cone v u) (3/4))
    (hw' : Good P (cone w u) (3/4)) :
    ∃ a : I × I, P.x j (a.1,line (cone v u) (cone w u) a.2) = 0 ∧
      P.y j (a.1,line (cone v u) (cone w u) a.2) = 0 := by
  have hu' : 0 < (u:ℝ) := lt_of_le_of_ne u.property.1 (by
    intro h; exact hu (Subtype.ext h.symm))
  apply through_origin
  · intro t ht
    have h := hv' j t
    unfold val at h
    rw [ht] at h
    apply forced_up _ h
    simp [tilt,cone,hv,bit,base]; linarith
  · intro t ht
    have h := hw' j t
    unfold val at h
    rw [ht] at h
    apply forced_down _ h
    simp [tilt,cone,hw,bit,base]; linarith

theorem closed_hits (P : Policy d) (v w : Pattern d) (j : Fin d) :
    IsClosed {u : I | ∃ a : I × I,
      P.x j (a.1,line (cone v u) (cone w u) a.2) = 0 ∧
      P.y j (a.1,line (cone v u) (cone w u) a.2) = 0} := by
  let b : (I × I × I) → I × Box d :=
    fun a => (a.2.1,line (cone v a.1) (cone w a.1) a.2.2)
  have hb : Continuous b := (continuous_fst.comp continuous_snd).prodMk (line_cone v w)
  let S := {a : I × I × I | P.x j (b a) = 0 ∧ P.y j (b a) = 0}
  have h : IsClosed S := (isClosed_eq ((P.hx j).comp hb) continuous_const).inter
    (isClosed_eq ((P.hy j).comp hb) continuous_const)
  convert isClosedMap_fst_of_compactSpace S h using 1
  ext u
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨(u,a),ha,rfl⟩
  · rintro ⟨⟨u,a⟩,ha,rfl⟩
    exact ⟨a,ha⟩

theorem closed_cost (P : Policy d) (v : Pattern d) (j : Fin d) (t : I) :
    IsClosed {u : I | val P (cone v u) j t ≤ 3/4} := by
  have h : Continuous (fun u => (t,cone v u)) := continuous_const.prodMk (cone_continuous v)
  have hx : Continuous (fun u => P.x j (t,cone v u)) := (P.hx j).comp h
  have hy : Continuous (fun u => P.y j (t,cone v u)) := (P.hy j).comp h
  have hq : Continuous (fun u => cone v u j) :=
    (continuous_apply j).comp (cone_continuous v)
  refine isClosed_le ?_ continuous_const
  unfold val F tilt
  fun_prop

theorem separate (P : Policy d) (v w : Pattern d) (j : Fin d) (hv : v j = false)
    (hw : w j = true)
    (hn : ∃ᶠ u in 𝓝[≠] (0:I), Good P (cone v u) (3/4) ∧ Good P (cone w u) (3/4)) :
    False := by
  have h₀ : Tendsto (id : I → I) (𝓝[≠] (0:I)) (𝓝 0) := nhdsWithin_le_nhds
  have hh : ∀ᶠ u in 𝓝[≠] (0:I), u ≠ 0 := self_mem_nhdsWithin
  obtain ⟨⟨t,s⟩,hx,hy⟩ := (closed_hits P v w j).mem_of_frequently_of_tendsto
    ((hn.and_eventually hh).mono (fun u a => opposite P v w j hv hw u a.2 a.1.1 a.1.2)) h₀
  have hc := (closed_cost P v j t).mem_of_frequently_of_tendsto
    (hn.mono (fun _ h => h.1 j t)) h₀
  change val P (cone v 0) j t ≤ 3/4 at hc
  have heq : line (cone v 0) (cone w 0) s = cone v 0 := by
    funext i; simp [line]
  simp only [heq] at hx hy
  unfold val F at hc
  rw [hx,hy] at hc
  norm_num at hc

theorem exponential {α : Type} [Fintype α] (M : α → Policy d) (h : Holds M (3/4)) :
    2^d ≤ Fintype.card α := by
  classical
  have hh : ∃ᶠ u in 𝓝[≠] (0:I), ∃ f : Pattern d → α, ∀ v, Good (M (f v)) (cone v u) (3/4) :=
    (Eventually.of_forall (fun u => Classical.axiomOfChoice
      (fun v : Pattern d => h (cone v u)))).frequently
  obtain ⟨f,hf⟩ := frequently_exists.mp hh
  have hi : Function.Injective f := by
    intro v w he
    funext j
    have hvw : ∃ᶠ u in 𝓝[≠] (0:I),
        Good (M (f v)) (cone v u) (3/4) ∧ Good (M (f v)) (cone w u) (3/4) :=
      hf.mono (fun u hu => ⟨hu v,by rw [he]; exact hu w⟩)
    cases h₁ : v j <;> cases h₂ : w j
    · rfl
    · exact False.elim (separate _ v w j h₁ h₂ hvw)
    · exact False.elim (separate _ w v j h₂ h₁ (hvw.mono fun _ h => h.symm))
    · rfl
  simpa [Pattern] using Fintype.card_le_of_injective f hi

def side (b : Bool) := if b then lower else upper

def recipes (v : Pattern d) : Policy d where
  x j p := (side (v j)).x (p.1,p.2 j)
  y j p := (side (v j)).y (p.1,p.2 j)
  hx j := (side (v j)).hx.comp
    (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))
  hy j := (side (v j)).hy.comp
    (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))
  xl j _ := (side (v j)).xl _
  xr j _ := (side (v j)).xr _
  yl j _ := (side (v j)).yl _
  yr j _ := (side (v j)).yr _

theorem covers : Holds (recipes (d := d)) (3/4) := by
  intro p
  have h (j : Fin d) : ∃ b : Bool, priced (side b) (p j) (3/4) := by
    rcases (best_of_two (3/4)).mpr le_rfl (p j) with hl|hr
    · exact ⟨false,hl⟩
    · exact ⟨true,hr⟩
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice h
  exact ⟨v,fun j t => hv j t⟩

theorem exact_size (d : ℕ) :
    (∃ M : (Pattern d → Policy d), Holds M (3/4) ∧ Fintype.card (Pattern d) = 2^d) ∧
    (∀ n, ∀ M : Fin n → Policy d, Holds M (3/4) → 2^d ≤ n) := by
  refine ⟨⟨recipes, covers, ?_⟩, ?_⟩
  · simp [Pattern]
  · intro n M h
    simpa using exponential M h

end ExactCube
