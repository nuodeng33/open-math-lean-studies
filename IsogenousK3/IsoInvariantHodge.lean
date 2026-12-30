import IsoInvariantReflection
import Mathlib.Data.Fintype.BigOperators

/-! K3 type weight two, with the line of divisors in the middle summand. -/
namespace IsoInvariant

open Matrix Finset
open scoped Classical

variable {K I : Type*} [Field K]

structure PeriodPair (p q : V K) : Prop where
  left : p ⬝ᵥ p = 0
  right : q ⬝ᵥ q = 0
  cross : p ⬝ᵥ q ≠ 0

def InPlane (p q u : V K) : Prop := ∃ a b : K, u = a • p + b • q

theorem PeriodPair.symm {p q : V K} (h : PeriodPair p q) : PeriodPair q p :=
  ⟨h.right, h.left, by rw [dotProduct_comm]; exact h.cross⟩

theorem InPlane.symm {p q u : V K} (h : InPlane p q u) : InPlane q p u := by
  obtain ⟨a,b,hu⟩ := h
  exact ⟨b,a,hu.trans (add_comm _ _)⟩

/-- Positive and negative labels refer to (2,0) and (0,2). The unlabeled part is (1,1). -/
def Piece (p q : V K) : Option Bool → X K → Prop
  | some true, x => ∃ a : K, x = (0, a • p)
  | some false, x => ∃ a : K, x = (0, a • q)
  | none, x => p ⬝ᵥ x.2 = 0 ∧ q ⬝ᵥ x.2 = 0

def Balanced [Fintype I] (F : Form K I) (p q : V K) : Prop :=
  ∀ (w : I → Option Bool) (z : I → X K), (∀ i, Piece p q (w i) (z i)) →
    (univ.filter fun i => w i = some true).card ≠
      (univ.filter fun i => w i = some false).card → F z = 0

def project (p q : V K) (x : X K) : Option Bool → X K
  | some true => (0, ((q ⬝ᵥ x.2) / (q ⬝ᵥ p)) • p)
  | some false => (0, ((p ⬝ᵥ x.2) / (p ⬝ᵥ q)) • q)
  | none => x - ((0, ((q ⬝ᵥ x.2) / (q ⬝ᵥ p)) • p) +
      (0, ((p ⬝ᵥ x.2) / (p ⬝ᵥ q)) • q))

theorem project_sum (p q : V K) (x : X K) : ∑ j, project p q x j = x := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  exact sub_add_cancel _ _

theorem project_piece {p q : V K} (h : PeriodPair p q) (x : X K) (j : Option Bool) :
    Piece p q j (project p q x j) := by
  rcases j with _|(_|_)
  · simp only [Piece, project, Prod.snd_sub, Prod.snd_add, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul, h.left, h.right, mul_zero, zero_add,
      add_zero, div_mul_cancel₀ _ h.cross, div_mul_cancel₀ _ h.symm.cross, sub_self, and_self]
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem rho_switch {p q u : V K} (h : PeriodPair p q) (hu : InPlane p q u)
    (hn : u ⬝ᵥ u ≠ 0) : ∃ r : K, rho u *ᵥ p = r • q := by
  obtain ⟨a,b,he⟩ := hu
  have hid : u ⬝ᵥ u = 2 * (u ⬝ᵥ p) * a := by
    rw [he]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      h.left, h.right, dotProduct_comm q p]
    ring
  have hc : (-2 / (u ⬝ᵥ u) * (u ⬝ᵥ p)) * a = (-1 : K) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hn, hid]
    ring
  refine ⟨-2 / (u ⬝ᵥ u) * (u ⬝ᵥ p) * b, ?_⟩
  rw [rho, mirror_apply, show ∀ c : K, c • u = c • (a • p + b • q) from fun c =>
    congrArg (c • ·) he, smul_add, smul_smul, smul_smul, hc, neg_one_smul, ← add_assoc,
    add_neg_cancel, zero_add]

theorem rho_middle {p q u x : V K} (hu : InPlane p q u)
    (hp : p ⬝ᵥ x = 0) (hq : q ⬝ᵥ x = 0) : rho u *ᵥ x = x := by
  obtain ⟨a,b,rfl⟩ := hu
  apply rho_fix
  simp [add_dotProduct, hp, hq]

theorem period_eigen {p q u v : V K} (h : PeriodPair p q) (hu : InPlane p q u)
    (hv : InPlane p q v) (hn : u ⬝ᵥ u ≠ 0) (hm : v ⬝ᵥ v ≠ 0) :
    ∃ a b : K, a * b = 1 ∧ rho u *ᵥ (rho v *ᵥ p) = a • p ∧
      rho u *ᵥ (rho v *ᵥ q) = b • q := by
  obtain ⟨a, ha⟩ := rho_switch h hv hm
  obtain ⟨b, hb⟩ := rho_switch h.symm hu.symm hn
  obtain ⟨c, hc⟩ := rho_switch h.symm hv.symm hm
  obtain ⟨d, hd⟩ := rho_switch h hu hn
  have hr : rho u *ᵥ (rho v *ᵥ p) = (a*b) • p := by rw [ha, mulVec_smul, hb, smul_smul]
  have hs : rho u *ᵥ (rho v *ᵥ q) = (c*d) • q := by rw [hc, mulVec_smul, hd, smul_smul]
  refine ⟨a*b, c*d, ?_, hr, hs⟩
  have ht := (rho_orthogonal hn (rho v *ᵥ p) (rho v *ᵥ q)).trans (rho_orthogonal hm p q)
  rw [hr, hs, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at ht
  exact mul_right_cancel₀ h.cross (ht.trans (one_mul _).symm)

def lift (g : Matrix Axis Axis K) : X K →ₗ[K] X K where
  toFun := act g
  map_add' x y := by simp [act, mulVec_add]
  map_smul' a x := by simp [act, mulVec_smul]

def pull (g : Matrix Axis Axis K) (F : Form K I) : Form K I :=
  F.compLinearMap (fun _ => lift g)

theorem pull_apply (g : Matrix Axis Axis K) (F : Form K I) (z : I → X K) :
    pull g F z = F (fun i => act g (z i)) := rfl

def factor (a b : K) (j : Option Bool) : K :=
  (if j = some true then a else 1) * (if j = some false then b else 1)

theorem piece_eigen {p q u v : V K} (hu : InPlane p q u) (hv : InPlane p q v)
    {a b : K} (ha : rho u *ᵥ (rho v *ᵥ p) = a • p)
    (hb : rho u *ᵥ (rho v *ᵥ q) = b • q) {j : Option Bool} {x : X K} (hx : Piece p q j x) :
    act (rho u * rho v) x = factor a b j • x := by
  rw [act_mul]
  rcases j with _|(_|_)
  · obtain ⟨hp, hq⟩ := hx
    simp [act, factor, rho_middle hv hp hq, rho_middle hu hp hq]
  · obtain ⟨c,rfl⟩ := hx
    simp [act, factor, mulVec_smul, hb, smul_comm c b]
  obtain ⟨c,rfl⟩ := hx
  simp [act, factor, mulVec_smul, ha, smul_comm c a]

variable [Fintype I]

theorem Balanced.phase {F : Form K I} {p q : V K} (h : Balanced F p q)
    {a b : K} (hab : a*b = 1) (w : I → Option Bool) (z : I → X K)
    (hz : ∀ i, Piece p q (w i) (z i)) :
    F (fun i => factor a b (w i) • z i) = F z := by
  rw [F.map_smul_univ]
  by_cases he : (univ.filter fun i => w i = some true).card =
      (univ.filter fun i => w i = some false).card
  · simp only [RingHom.id_apply, factor, prod_mul_distrib]
    rw [← prod_filter (s := univ) (fun i => w i = some true) (fun _ => a),
      ← prod_filter (s := univ) (fun i => w i = some false) (fun _ => b),
      prod_const, prod_const, he, ← mul_pow, hab, one_pow, one_smul]
  rw [h w z hz he, smul_zero]

/-- The bidegree condition forces invariance under a product of any two plane reflections. -/
theorem Balanced.reflect {F : Form K I} {p q : V K} (h : Balanced F p q)
    (hp : PeriodPair p q) {u v : V K} (hu : InPlane p q u) (hv : InPlane p q v)
    (hn : u ⬝ᵥ u ≠ 0) (hm : v ⬝ᵥ v ≠ 0) (z : I → X K) :
    F (fun i => act (rho u) (act (rho v) (z i))) = F z := by
  obtain ⟨a,b,hab,ha,hb⟩ := period_eigen hp hu hv hn hm
  have he : (fun i => ∑ j, project p q (z i) j) = z := funext fun i => project_sum p q (z i)
  have hex : ∀ G : Form K I, G z =
      ∑ w : I → Option Bool, G (fun i => project p q (z i) (w i)) := by
    intro G
    exact (congrArg G he.symm).trans (G.map_sum (fun i => project p q (z i)))
  have hfix : pull (rho u * rho v) F z = F z := by
    rw [hex, hex F]
    apply sum_congr rfl
    intro w _
    have hw := fun i => project_piece hp (z i) (w i)
    rw [pull_apply]
    exact (congrArg F (funext fun i => piece_eigen hu hv ha hb (hw i))).trans
      (h.phase hab w _ hw)
  simpa only [pull_apply, act_mul] using hfix

end IsoInvariant
