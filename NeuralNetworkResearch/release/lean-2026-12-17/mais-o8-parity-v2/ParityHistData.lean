import ParityHistWeight

/-! The branch input is strictly one step: a radius multiplier, quadratic
drift and a transverse inverse defined on the whole compact box. The
three weighted Lipschitz tests are *local*, independent of word length. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset

structure Dynamics (ι : Type) where
  box : Set Plane
  compact : IsCompact box
  span : Set ℝ
  R : ℝ
  hR : 0 < R
  rad : ι → Row → ℝ
  drift : ι → Row → ℝ
  F : ι → Row → Plane
  inv : ι → Row → Plane
  ρ : ℝ
  hρ : 0 ≤ ρ
  hρ1 : ρ < 1
  A : ℝ
  hA : 0 ≤ A
  θ : ℝ
  ht : 0 < θ
  w : ℝ
  hw : 0 < w
  k : ℝ
  hk : k < 1

variable {ι : Type} (D : Dynamics ι)

def slab : Set Row := Icc 0 D.R ×ˢ (D.span ×ˢ D.box)

structure Local : Prop where
  rad_maps : ∀ a u, u ∈ slab D → D.rad a u ∈ Icc 0 (u.1*D.ρ)
  drift_size : ∀ a u, u ∈ slab D → |D.drift a u| ≤ D.A * (1-D.ρ^2) * u.1^2
  inv_maps : ∀ a u, u ∈ slab D → D.inv a u ∈ D.box
  right : ∀ a u, u ∈ slab D → D.F a (u.1,u.2.1,D.inv a u) = u.2.2
  left : ∀ a u, u ∈ slab D → D.F a u ∈ D.box → D.inv a (u.1,u.2.1,D.F a u) = u.2.2
  rc : ∀ a, ContinuousOn (D.rad a) (slab D)
  sc : ∀ a, ContinuousOn (D.drift a) (slab D)
  xc : ∀ a, ContinuousOn (D.inv a) (slab D)
  base : ∀ a u v, u ∈ slab D → v ∈ slab D → ∀ M, close D.w M u v →
    dist (D.rad a u) (D.rad a v) ≤ D.w * (D.k*(M*D.θ)) ∧
    dist (D.drift a u) (D.drift a v) ≤ D.w * ((D.k-D.θ)*M)
  transverse : ∀ a u v, u ∈ slab D → v ∈ slab D → ∀ M,
    dist u.1 v.1 ≤ D.w*M → dist u.2.1 v.2.1 ≤ D.w*M → dist u.2.2 v.2.2 ≤ M*D.θ →
    dist (D.inv a u) (D.inv a v) ≤ D.k*M

structure EndData (r s : ℝ) (y : Plane) : Prop where
  hr : r ∈ Icc 0 D.R
  hy : y ∈ D.box
  hs : Icc (s - D.A*r^2) (s + D.A*r^2) ⊆ D.span

def bound (r : ℝ) (i : ℕ) := r*D.ρ^i
def band (r : ℝ) (i : ℕ) := D.A * (bound D r i)^2
def stage (r s : ℝ) (i : ℕ) : Set Row :=
  Icc 0 (bound D r i) ×ˢ (Icc (s - band D r i) (s + band D r i) ×ˢ D.box)

variable {n : ℕ} {r s : ℝ} {y : Plane}

def domain (n : ℕ) (r s : ℝ) : Set (ListOf n) :=
  {z | ∀ i : Fin (n+1), z i ∈ stage D r s i.val}

theorem compact_domain (n : ℕ) (r s : ℝ) : IsCompact (domain D n r s) := by
  apply isCompact_pi_infinite
  intro i
  exact isCompact_Icc.prod (isCompact_Icc.prod D.compact)

theorem bounds (hr : 0 ≤ r) (j : ℕ) :
    0 ≤ bound D r j ∧ bound D r j ≤ r ∧ 0 ≤ band D r j ∧ band D r j ≤ D.A*r^2 := by
  have h : 0 ≤ bound D r j := mul_nonneg hr (pow_nonneg D.hρ _)
  have k : bound D r j ≤ r :=
    mul_le_of_le_one_right hr (pow_le_one₀ D.hρ D.hρ1.le)
  exact ⟨h,k,mul_nonneg D.hA (sq_nonneg _),mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h k _) D.hA⟩

theorem nonempty_domain (n : ℕ) (e : EndData D r s y) : (domain D n r s).Nonempty := by
  refine ⟨fun _ => (0,s,y), fun i => ?_⟩
  obtain ⟨h,_,k,_⟩ := bounds D e.hr.1 i
  exact ⟨⟨le_rfl,h⟩,⟨sub_le_self _ k,le_add_of_nonneg_right k⟩,e.hy⟩

theorem stage_slab (e : EndData D r s y) (j : ℕ) : stage D r s j ⊆ slab D := by
  rintro u ⟨⟨h,t⟩,⟨l,m⟩,z⟩
  obtain ⟨_,k,_,b⟩ := bounds D e.hr.1 j
  exact ⟨⟨h,t.trans (k.trans e.hr.2)⟩,e.hs ⟨(sub_le_sub_left b s).trans l,
    m.trans (add_le_add_left b s)⟩, z⟩

def image (a : ι) (u : Row) : Row := (D.rad a u,u.2.1 + D.drift a u,D.F a u)

def path (letter : Fin n → ι) (r s : ℝ) (y : Plane) (z : ListOf n) : Prop :=
  (∀ i, z i ∈ slab D) ∧ (z 0).1 = r ∧ (z (Fin.last n)).2 = (s,y) ∧
    ∀ i : Fin n, z i.succ = image D (letter i) (z i.castSucc)

def step (letter : Fin n → ι) (r s : ℝ) (y : Plane) (z : ListOf n) : ListOf n := fun j =>
  (Fin.cases (motive := fun _ => ℝ) r
      (fun i => D.rad (letter i) (z i.castSucc)) j,
   Fin.lastCases (motive := fun _ => ℝ × Plane) (s,y)
      (fun i => ((z i.succ).2.1 - D.drift (letter i) (z i.castSucc),
        D.inv (letter i) ((z i.castSucc).1,(z i.castSucc).2.1,(z i.succ).2.2))) j)

end MAIS.CoinLine.Parity.History

