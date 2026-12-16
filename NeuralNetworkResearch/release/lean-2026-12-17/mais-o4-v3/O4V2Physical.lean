import O4V2Ball
import MAISO4Stationary
import O4V2Strict
/-! Original squared Gram constraints and the paper's D, R, power penalty
and threshold exponents. We work in full coordinates for now, so every
zero and dependent column is permitted. -/
open scoped BigOperators Classical Topology
open Set Filter
namespace MAIS.O4.V2.Physical
noncomputable section
open Rank O4FirstCap
variable {n m : ℕ}
abbrev Pair (m : ℕ) := Fin m × Fin m
abbrev Edge (m : ℕ) := {z : Pair m // z.1 < z.2}
def tri (m : ℕ) : Finset (Pair m) := Finset.univ.filter (fun z => z.1 ≤ z.2)
def T (m : ℕ) := m*(m+3)
theorem tri_card (m : ℕ) : (tri m).card * 4 + m * 4 = 2*T m := by
  let f (i j : Fin m) : ℕ := if i ≤ j then 1 else 0
  have hf (i j : Fin m) : f i j + f j i = 1 + if i=j then 1 else 0 := by
    rcases lt_trichotomy i j with h|h|h
    · simp [f,h.le,h.not_ge,h.ne]
    · subst j; simp [f]
    · simp [f,h.le,h.not_ge,h.ne']
  have h : (tri m).card = ∑ i, ∑ j, f i j := by
    calc
      _ = ∑ _z ∈ tri m, (1:ℕ) := by simp
      _ = _ := by
        rw [tri,Finset.sum_filter,Fintype.sum_prod_type]
  have he : (tri m).card + (tri m).card = m*m + m := by
    rw [h]
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib,hf]
    simp [Finset.sum_add_distrib,Nat.mul_add]
  unfold T
  nlinarith

def R (q : ℝ) (p : Params n m) : ℝ := radius q (Matrix.of p.1) p.2
def G (p : Params n m) (i j : Fin m) : ℝ := (Matrix.transpose p.1 * Matrix.of p.1) i j
def D (p : Params n m) : ℝ := (∏ z ∈ tri m, G p z.1 z.2) * ∏ i, G p i i
def J (p : Params n m) : ℝ := (∑ i, ∑ r, (p.1 r i)^(T m+8)) + ∑ i, (p.2 i)^(T m+8)
def F (h : ℝ) (z : Edge m) (p : Params n m) : ℝ :=
  h * G p z.val.1 z.val.1 * G p z.val.2 z.val.2 - (G p z.val.1 z.val.2)^2

theorem RC (q : ℝ) : Continuous (R (n:=n) (m:=m) q) := by
  unfold R radius; simp only [Matrix.of_apply]; fun_prop

theorem DC : Continuous (D (n:=n) (m:=m)) := by
  unfold D G; simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply]; fun_prop

theorem JC : Continuous (J (n:=n) (m:=m)) := by unfold J; fun_prop

theorem FC (h : ℝ) (z : Edge m) : Continuous (F (n:=n) h z) := by
  unfold F G; simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply]; fun_prop

theorem JN (p : Params n m) : 0 ≤ J p := by
  have he : Even (T m+8) := by
    unfold T
    rcases Nat.even_or_odd m with h|h
    · exact (h.mul_right _).add (by decide)
    · exact (Even.mul_left (h.add_odd (by decide)) _).add (by decide)
  exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => he.pow_nonneg _)
    (Finset.sum_nonneg fun _ _ => he.pow_nonneg _)

theorem F_iff (p : Params n m) {h : ℝ} (hh : 0 ≤ h) :
    (∀ z, 0 ≤ F h z p) ↔ gramCap (n:=n) (m:=m) p.1 (Real.sqrt h) := by
  rw [Select.gram_squared (Real.sqrt_nonneg _),Real.sq_sqrt hh]
  constructor
  · intro hx i j hij
    rcases hij.lt_or_gt with h|h
    · exact sub_nonneg.mp (hx ⟨(i,j),h⟩)
    · have hs : G p j i = G p i j := by simp [G,Matrix.mul_apply,mul_comm]
      change (G p i j)^2 ≤ _ * G p i i * G p j j
      rw [← hs,mul_right_comm]
      exact sub_nonneg.mp (hx ⟨(j,i),h⟩)
  · intro hx z
    exact sub_nonneg.mpr (hx _ _ z.prop.ne)

theorem compact {q : ℝ} (hq : 0 < q) : IsCompact {p : Params n m | 0 ≤ R q p} := by
  let M := (1+16*(m:ℝ)/3 + (m:ℝ)*(1+16*m/3)^2)/q^2
  let lo : Params n m := (fun _ _ => -Real.sqrt M,fun _ => -Real.sqrt M)
  let hi : Params n m := (fun _ _ => Real.sqrt M,fun _ => Real.sqrt M)
  apply (isCompact_Icc (a:=lo) (b:=hi)).of_isClosed_subset (isClosed_le continuous_const (RC q))
  intro p hp
  have ha : (∑ i, ∑ r, (p.1 r i)^2) + ∑ i, (p.2 i)^2 ≤ M := by
    apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
    rw [mul_comm]; exact sub_nonneg.mp hp
  have hd (r : Fin n) (i : Fin m) : |p.1 r i| ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    refine le_trans ?_ ha
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact le_trans (Finset.single_le_sum (f:=fun r => (p.1 r i)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ r)) (Finset.single_le_sum (f:=fun i => ∑ r, (p.1 r i)^2)
        (fun _ _ => by positivity) (Finset.mem_univ i))
  have hb (i : Fin m) : |p.2 i| ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    refine le_trans ?_ ha
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact ⟨⟨fun r i => (abs_le.mp (hd r i)).1,fun i => (abs_le.mp (hb i)).1⟩,
    ⟨fun r i => (abs_le.mp (hd r i)).2,fun i => (abs_le.mp (hb i)).2⟩⟩

def tilt (p : Params n m) (r : Fin n) (δ : ℝ) : Params n m :=
  (fun u i => p.1 u i + (if u=r then δ^2 else 0),p.2)

theorem tilt_zero (p : Params n m) (r : Fin n) : tilt p r 0 = p := by
  simp [tilt]

theorem tilt_cont (p : Params n m) (r : Fin n) : Continuous (tilt p r) := by
  apply Continuous.prodMk _ continuous_const
  apply continuous_pi; intro u; apply continuous_pi; intro i
  by_cases h : u = r <;> simp [h] <;> fun_prop

theorem gram_tilt (p : Params n m) (r : Fin n) (i j : Fin m) (δ : ℝ) :
    G (tilt p r δ) i j = G p i j + δ^2 * (p.1 r i+p.1 r j) + (δ^2)^2 := by
  have h (u : Fin n) :
      (tilt p r δ).1 u i * (tilt p r δ).1 u j = p.1 u i * p.1 u j +
        if u = r then δ^2*(p.1 r i+p.1 r j) + (δ^2)^2 else 0 := by
    by_cases h : u=r
    · subst u; simp [tilt]; ring
    · simp [tilt,h]
  simp only [G,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,h,Finset.sum_add_distrib]
  simp [add_assoc]

theorem axis (p : Params n m) (r : Fin n) : Witness.Axis (D ∘ tilt p r) (2*T m) := by
  rw [← tri_card]
  have ha (i j : Fin m) : Witness.Axis (fun δ => G (tilt p r δ) i j) 4 := by
    simp_rw [gram_tilt]
    exact Witness.Axis.quad _ _
  have h1 := Witness.Axis.prod (tri m) (fun z δ => G (tilt p r δ) z.1 z.2) 4
    (fun z => ha z.1 z.2)
  have h2 := Witness.Axis.prod (Finset.univ : Finset (Fin m)) (fun i δ =>
    G (tilt p r δ) i i) 4 (fun i => ha i i)
  rw [Finset.card_univ,Fintype.card_fin] at h2
  exact h1.mul h2

theorem slack (p : Params n m) (r : Fin n) {h : ℝ} (hf : ∀ z, 0 ≤ F h z p) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z, 0 ≤ F h z (tilt p r δ) + δ := by
  rw [Filter.eventually_all]
  rintro ⟨⟨i,j⟩,hij⟩
  let a := G p i i
  let b := G p j j
  let c := G p i j
  let A := fun δ : ℝ => p.1 r i+p.1 r i+δ^2
  let B := fun δ : ℝ => p.1 r j+p.1 r j+δ^2
  let C := fun δ : ℝ => p.1 r i+p.1 r j+δ^2
  let H := fun δ : ℝ => h * (a*B δ+A δ*b+δ^2*A δ*B δ) - C δ*(2*c+δ^2*C δ)
  have hh : Continuous (fun δ => 1+δ*H δ) := by unfold H A B C; fun_prop
  have hp : ∀ᶠ δ in 𝓝 (0:ℝ), 0 < 1+δ*H δ :=
    hh.continuousAt.eventually (lt_mem_nhds (by simp))
  filter_upwards [eventually_mem_nhdsWithin, hp.filter_mono nhdsWithin_le_nhds] with δ hd hpos
  have ht : 0 < δ*(1+δ*H δ) := mul_pos hd hpos
  refine le_trans (add_nonneg (hf ⟨(i,j),hij⟩) ht.le) (le_of_eq ?_)
  simp only [F,H,A,B,C,a,b,c,gram_tilt]
  ring

def d (p : Params n m) (r : Fin n) (i : Fin m) (x : X m) :=
  ∑ j, (p.1 r i + p.1 r j) * x j
def e (x : X m) := ∑ j, x j

theorem tilt_score (p : Params n m) (r : Fin n) (i : Fin m) (δ : ℝ) (x : X m) :
    score (n:=n) (tilt p r δ).1 (tilt p r δ).2 i x = score (n:=n) p.1 p.2 i x +
      δ^2 * d p r i x + (δ^2)^2 * e x := by
  change p.2 i + ∑ j, G (tilt p r δ) i j * x j =
    p.2 i + (∑ j, G p i j * x j) + δ^2 * d p r i x + (δ^2)^2 * e x
  simp only [gram_tilt,d,e,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,mul_assoc,add_assoc]

theorem risk (p : Params n m) (r : Fin n) {S y : ℝ} (hs : 0 ≤ S) (hu : S ≤ 1)
    (hl : objective S p ≤ y) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), δ/2 ≤ y+δ-objective S (tilt p r δ) := by
  let A := ∑ i, first S (n:=n) p.1 p.2 i (d p r i)
  let B := ∑ i, quad S (n:=n) p.1 p.2 i (d p r i) e
  let C := ∑ _i : Fin m, fourth S (m:=m) e
  let H := fun δ : ℝ => 2*δ*A + δ^3*B + δ^7*C
  have hc : Continuous H := by unfold H; fun_prop
  have ht : ∀ᶠ δ in 𝓝 (0:ℝ), H δ < 1/2 := hc.continuousAt.eventually (gt_mem_nhds (by
    norm_num [H]))
  filter_upwards [eventually_mem_nhdsWithin, ht.filter_mono nhdsWithin_le_nhds] with δ hd he
  have hh : δ * H δ < δ * (1/2) := mul_lt_mul_of_pos_left he hd
  have hb : objective S (tilt p r δ) ≤ objective S p + δ*H δ := by
    have hx := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      row_envelope hs hu (W:=Matrix.of p.1) (U:=Matrix.of (tilt p r δ).1)
      (b:=p.2) (a:=(tilt p r δ).2) (i:=i) (d:=d p r i) (e:=e)
      (by unfold d; fun_prop) (by unfold e; fun_prop) (δ^2) (tilt_score p r i δ)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hx
    refine hx.trans_eq ?_
    simp only [objective,tied_total,H,A,B,C]
    ring!
  linarith

def candidate (n m : ℕ) (q h y δ : ℝ) :=
  Witness.M (R (n:=n) (m:=m) q) D (objective (1-q)) J (F h) y (T m) δ

theorem strict_iff (n m : ℕ) (hn : 0 < n) {q h y : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hh : h ∈ Icc (0:ℝ) 1) :
    frontier m n (1-q) (Real.sqrt h) ≤ y ↔
      ∀ᶠ δ in 𝓝[>] (0:ℝ), candidate n m q h y δ := by
  have hs := sub_nonneg.mpr hq'.le
  have hu := sub_le_self (1:ℝ) hq.le
  have hc := objective_continuous n m hs hu
  have hr : Real.sqrt h ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hh.2⟩
  have hw {δ : ℝ} (hd : 0 < δ) := Witness.signedMax _ _ _ _ _ y (T m) (RC q) DC hc JC (FC h) JN (compact hq) hd
  constructor
  · intro hy
    obtain ⟨W,b,⟨hg,he⟩,hb⟩ := attain_inner n m hq hq' ⟨Real.sqrt_nonneg h,hr⟩
    let p : Params n m := (W,b)
    let r : Fin n := ⟨0,hn⟩
    have hx : 0 < R q (tilt p r 0) := by rw [tilt_zero]; exact zero_lt_one.trans_le hb
    have hz := Witness.fromPath _ _ _ _ _ y (T m) (RC q) JC (tilt p r) (tilt_cont p r)
      hx (axis p r) (slack p r ((F_iff p hh.1).mpr hg)) (risk p r hs hu (he.trans_le hy))
    filter_upwards [eventually_mem_nhdsWithin,hz] with δ hd hh'
    exact (hw hd).mp hh'
  · intro he
    have hz : ∀ᶠ δ in 𝓝[>] (0:ℝ),
        Witness.W (R (n:=n) (m:=m) q) D (objective (1-q)) J (F h) y (T m) δ := by
      filter_upwards [eventually_mem_nhdsWithin,he] with δ hd hh'
      exact (hw hd).mpr hh'
    obtain ⟨p,_,hf,hl⟩ := Witness.limits _ _ _ _ _ y (T m) (RC q) DC hc JC (FC h) JN
      (compact hq) hz.frequently
    exact (cap_lower ((F_iff p hh.1).mp hf) p.2).trans hl

#print axioms tri_card
#print axioms compact
#print axioms F_iff
#print axioms axis
#print axioms slack
#print axioms risk
#print axioms strict_iff
end
end MAIS.O4.V2.Physical
