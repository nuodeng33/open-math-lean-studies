import ParityHistAlive
/-! Appendix C.4. We count *words* seen in an entire transverse square,
uniformly over all allowed amplitudes and longitudinal coordinates.
The square center need not be reachable. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset Filter
open scoped Classical Topology
variable {ι : Type} {D : Dynamics ι} {P : Guard ι} {Z : Set Row}
  {n k : ℕ} {w : Fin n → ι} {x : Plane} {e : ℝ}


def Trail (D : Dynamics ι) (P : Guard ι) (Z : Set Row)
    (w : Fin n → ι) (z : ListOf n) :=
  (∀ i, z i ∈ Z) ∧ ∀ i : Fin n, P (w i) (z i.castSucc) ∧
    z i.succ = History.image D (w i) (z i.castSucc)

def endings (D : Dynamics ι) (P : Guard ι) (Z : Set Row)
    (x : Plane) (e : ℝ) (w : Fin n → ι) : Set Plane :=
  {y | ∃ z : ListOf n, Trail D P Z w z ∧ dist (z 0).2.2 x ≤ e ∧ (z (Fin.last n)).2.2 = y}

variable [Fintype ι]

def observed (D : Dynamics ι) (P : Guard ι) (Z : Set Row)
    (x : Plane) (e : ℝ) (n : ℕ) : Finset (Fin n → ι) :=
  Finset.univ.filter fun w => (endings D P Z x e w).Nonempty

theorem observed_iff :
    w ∈ observed D P Z x e n ↔ ∃ z : ListOf n, Trail D P Z w z ∧ dist (z 0).2.2 x ≤ e := by
  rw [observed, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  exact ⟨fun ⟨_,z,hz,he,_⟩ => ⟨z,hz,he⟩,fun ⟨z,hz,he⟩ => ⟨_,z,hz,he,rfl⟩⟩

omit [Fintype ι] in
theorem trail_split {u : Fin (k+n) → ι} {z : ListOf (k+n)}
    (h : Trail D P Z u z) :
    Trail D P Z (fun i : Fin k => u (i.castAdd n))
      (fun i : Fin (k+1) => z ⟨i.val,by omega⟩) ∧
    Trail D P Z (fun i : Fin n => u (i.natAdd k))
      (fun i : Fin (n+1) => z ⟨k+i.val,by omega⟩) := by
  refine ⟨⟨fun _ => h.1 _,fun i => ?_⟩,⟨fun _ => h.1 _,fun i => ?_⟩⟩
  · exact h.2 (i.castAdd n)
  · exact h.2 (i.natAdd k)

def Net (S : Set Plane) (e : ℝ) (B : Finset Plane) :=
  ∀ x ∈ S, ∃ y ∈ B, dist x y ≤ e

theorem observed_split (D : Dynamics ι) (P : Guard ι) (Z : Set Row)
    (x : Plane) (e : ℝ) (k n : ℕ)
    (B : (Fin k → ι) → Finset Plane)
    (hB : ∀ u, Net (endings D P Z x e u) e (B u)) :
    observed D P Z x e (k+n) ⊆
      (observed D P Z x e k).biUnion (fun u => (B u).biUnion fun y =>
        (observed D P Z y e n).image (Fin.append u)) := by
  intro w hw
  obtain ⟨z,hz,he⟩ := observed_iff.mp hw
  obtain ⟨h₁,h₂⟩ := trail_split hz
  let u := fun i : Fin k => w (i.castAdd n)
  have hm : (z ⟨k,by omega⟩).2.2 ∈ endings D P Z x e u := ⟨_,h₁,he,rfl⟩
  obtain ⟨y,hy,hd⟩ := hB u _ hm
  refine mem_biUnion.mpr ⟨u,observed_iff.mpr ⟨_,h₁,he⟩,mem_biUnion.mpr
    ⟨y,hy,mem_image.mpr ⟨fun i : Fin n => w (i.natAdd k),
      observed_iff.mpr ⟨_,h₂,hd⟩,?_⟩⟩⟩
  funext i
  refine Fin.addCases (m:=k) (n:=n) (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left];rfl
  · simp only [Fin.append_right]

theorem observed_sum (D : Dynamics ι) (P : Guard ι) (Z : Set Row)
    (x : Plane) (e : ℝ) (k n N : ℕ)
    (hB : ∀ u : Fin k → ι, ∃ B : Finset Plane,
      Net (endings D P Z x e u) e B ∧ B.card ≤ N)
    (A : ℝ) (hA : 0 ≤ A)
    (h : ∀ y, ((observed D P Z y e n).card : ℝ) ≤ A) :
    ((observed D P Z x e (k+n)).card : ℝ) ≤
      (observed D P Z x e k).card * (N * A) := by
  choose B hv hb using hB
  have H := (Finset.card_le_card (observed_split D P Z x e k n B hv)).trans
    (Finset.card_biUnion_le)
  apply le_trans ((Nat.cast_le (α:=ℝ)).mpr H)
  rw [Nat.cast_sum]
  rw [←nsmul_eq_mul,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro u hu
  apply le_trans ((Nat.cast_le (α:=ℝ)).mpr (Finset.card_biUnion_le))
  rw [Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb u)) hA)
  rw [←nsmul_eq_mul,←Finset.sum_const]
  apply Finset.sum_le_sum
  exact fun y _ => (Nat.cast_le.mpr Finset.card_image_le).trans (h y)

end MAIS.CoinLine.Parity.History
end

/-! Iterating a fixed local block multiplicity. No bound for global
long words is assumed or built by enumerating prefixes. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset Filter
open scoped Classical Topology
variable {ι : Type} {D : Dynamics ι} {P : Guard ι} {Z : Set Row}
  {n k : ℕ} {w : Fin n → ι} {x : Plane} {e : ℝ}


variable [Fintype ι] {M L : ℝ} {N : ℕ}

structure Block (D : Dynamics ι) (P : Guard ι) (Z : Set Row)
    (e : ℝ) (k N : ℕ) (M L : ℝ) : Prop where
  k_pos : 0 < k
  M_nonneg : 0 ≤ M
  L_large : 1 ≤ L
  rate : M * N ≤ L^k
  local_count : ∀ x, ((observed D P Z x e k).card : ℝ) ≤ M
  mesh : ∀ x, ∀ u : Fin k → ι, ∃ B : Finset Plane,
    Net (endings D P Z x e u) e B ∧ B.card ≤ N

def startCost (ι : Type) [Fintype ι] (k : ℕ) : ℝ := ((Fintype.card ι : ℝ) + 1)^k

theorem observed_growth (h : Block D P Z e k N M L) (n : ℕ) (x : Plane) :
    ((observed D P Z x e n).card : ℝ) ≤ startCost ι k * L^n := by
  have hp : 0 ≤ startCost ι k := by unfold startCost; positivity
  have hL := zero_le_one.trans h.L_large
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hk : n < k
    · have hu := card_le_univ (observed D P Z x e n)
      rw [Fintype.card_fun,Fintype.card_fin] at hu
      apply le_trans ((Nat.cast_le (α:=ℝ)).mpr hu)
      rw [Nat.cast_pow]
      apply le_trans _ (le_mul_of_one_le_right hp (one_le_pow₀ h.L_large))
      apply le_trans _ (pow_le_pow_right₀ (show (1:ℝ) ≤ Fintype.card ι + (1:ℝ) by simp) hk.le)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) n
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hk)
    have hk' : m < k+m := by have := h.k_pos; omega
    have hA : 0 ≤ startCost ι k * L^m := by positivity
    apply le_trans (observed_sum D P Z x e k m N (h.mesh x) _ hA (ih m hk'))
    apply le_trans (mul_le_mul_of_nonneg_right (h.local_count x)
      (mul_nonneg (Nat.cast_nonneg _) hA))
    rw [←mul_assoc, pow_add]
    apply le_trans (mul_le_mul_of_nonneg_right h.rate hA)
    exact le_of_eq (by ring)

theorem global_count (h : Block D P Z e k N M L) (n : ℕ) (A : Finset Plane) :
    (((A.biUnion fun x => observed D P Z x e n).card : ℕ) : ℝ) ≤
      A.card * (startCost ι k * L^n) := by
  apply le_trans ((Nat.cast_le (α:=ℝ)).mpr Finset.card_biUnion_le)
  rw [Nat.cast_sum,←nsmul_eq_mul,←Finset.sum_const]
  exact Finset.sum_le_sum (fun x _ => observed_growth h n x)

#print axioms observed_growth

end MAIS.CoinLine.Parity.History
end

/-! The C.4 count and inverse determinant budget at a terminal
neighborhood. Closeness to it at *every* stage follows from
endpoint data, not from a per-iteration reset of the drift. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset Filter
open scoped Classical Topology
variable {ι : Type} {D : Dynamics ι} {P : Guard ι} {Z : Set Row}
  {n k : ℕ} {w : Fin n → ι} {x : Plane} {e : ℝ}

variable [Fintype ι] {M L b r : ℝ} {T : Set ℝ} {N : ℕ}

def tube (D : Dynamics ι) (r : ℝ) (T : Set ℝ) :=
  {u : Row | u ∈ slab D ∧ u.1 ≤ r ∧
    ∃ s ∈ T, u.2.1 ∈ Icc (s-D.A*r^2) (s+D.A*r^2)}

omit [Fintype ι] in
theorem cell_in_tube (h : Local D) {r' : ℝ} {v : Base} (hv : v ∈ cell D P r' T w)
    (hr : r' ≤ r) (i : Fin (n+1)) :
    run D w r' v i ∈ tube D r T := by
  obtain ⟨h₀,h₁,_⟩ := path_bounds h hv.1.2 (clean_path hv.1) i
  obtain ⟨hbn,hbr,_⟩ := bounds D hv.1.2.hr.1 i.val
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbn (hbr.trans hr) 2) D.hA
  exact ⟨hv.1.1 i,h₀.2.trans (hbr.trans hr),_,hv.2.1,
    (sub_le_sub_left hsq _).trans h₁.1,h₁.2.trans (add_le_add_left hsq _)⟩

theorem budget_of_block (h : Local D) (H : Block D P (tube D r T) e k N M L)
    (hb : 0 ≤ b) {A : Finset Plane} (hA : Net D.box e A)
    {r' : ℝ} (hr : r' ≤ r) (n : ℕ) :
    Budget D (Finset.univ : Finset (Fin n → ι)) (cell D P r' T) b
      (A.card * startCost ι k * L) (L*b*D.ρ) := by
  intro j
  refine ⟨A.biUnion (fun x => observed D P (tube D r T) x e (j.val+1)),?_,?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (global_count H (j.val+1) A)
        (pow_nonneg hb _)) (pow_nonneg D.hρ _))
    rw [mul_pow,mul_pow,pow_succ]
    exact le_of_eq (by ring)
  · intro w _ hv
    obtain ⟨v,hv⟩ := hv
    obtain ⟨x,hx,hd⟩ := hA v.2 (hv.1.1 0).2.2
    apply mem_biUnion.mpr
    refine ⟨x,hx,observed_iff.mpr ⟨run D (cut w j.isLt) r' v,⟨?_,?_⟩,hd⟩⟩
    · intro i
      rw [cut_run]
      exact cell_in_tube h hv hr _
    · intro i
      exact ⟨cut_keep j.isLt hv.2.2 i (Nat.zero_le _),run_succ ..⟩

#print axioms budget_of_block

end MAIS.CoinLine.Parity.History
end

/-! A nonempty diameter ball is covered in the transverse sup norm
by (floor(2A)+1)^2 radius-e balls if its diameter is at most A*e.
No area assumption on the set is made. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset Filter
open scoped Classical Topology
variable {ι : Type} {D : Dynamics ι} {P : Guard ι} {Z : Set Row}
  {n k : ℕ} {w : Fin n → ι} {x : Plane} {e : ℝ}


def grid1 (c e A : ℝ) :=
  (Finset.range (⌊2*A⌋₊+1)).image fun j : ℕ => c-A*e + (j:ℝ)*e

theorem grid1_cover {c A u : ℝ} (he : 0 < e) (hu : |u-c| ≤ A*e) :
    ∃ y ∈ grid1 c e A, |u-y| ≤ e := by
  let a := (u-(c-A*e))/e
  obtain ⟨hl,hh⟩ := abs_le.mp hu
  have hn : 0 ≤ a := div_nonneg (by linarith only [hl]) he.le
  have ha : a ≤ 2*A := (div_le_iff₀ he).mpr (by linarith only [hh])
  refine ⟨_,mem_image.mpr ⟨⌊a⌋₊,mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ha)),rfl⟩,?_⟩
  have hr := (le_div_iff₀ he).mp (show (⌊a⌋₊ : ℝ) ≤ (u-(c-A*e))/e from Nat.floor_le hn)
  have hr' := (div_lt_iff₀ he).mp (show (u-(c-A*e))/e < (⌊a⌋₊ : ℝ)+1 from Nat.lt_floor_add_one a)
  exact abs_le.mpr ⟨by linarith only [hr,he],by linarith only [hr']⟩

theorem plane_net {S : Set Plane} {A : ℝ} (he : 0 < e)
    (h : ∀ y ∈ S, ∀ z ∈ S, dist y z ≤ A*e) :
    ∃ B : Finset Plane, Net S e B ∧ B.card ≤ (⌊2*A⌋₊+1)^2 := by
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx⟩ := hs
    refine ⟨(grid1 x.1 e A) ×ˢ (grid1 x.2 e A),?_,?_⟩
    · intro y hy
      have hd := h y hy x hx
      rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at hd
      obtain ⟨a,ha,ha'⟩ := grid1_cover he hd.1
      obtain ⟨b,hb,hb'⟩ := grid1_cover he hd.2
      refine ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
      exact max_le ha' hb'
    · rw [Finset.card_product,pow_two]
      exact Nat.mul_le_mul (Finset.card_image_le.trans_eq (Finset.card_range _))
        (Finset.card_image_le.trans_eq (Finset.card_range _))
  · exact ⟨∅,fun x hx => (hs ⟨x,hx⟩).elim,Nat.zero_le _⟩

theorem box_net (D : Dynamics ι) (he : 0 < e) :
    ∃ A : Finset Plane, Net D.box e A := by
  obtain ⟨A,ha⟩ := D.compact.elim_finite_subcover (fun x : Plane => ball x e)
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self he⟩)
  refine ⟨A,?_⟩
  intro x hx
  obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (ha hx)
  exact ⟨y,hy,(mem_ball.mp hd).le⟩

end MAIS.CoinLine.Parity.History
end

/-! Explicit square image diameter and a numerical mesh cost per
k-step block. The only perturbation bound here is single-letter. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset Filter
open scoped Classical Topology
variable {ι : Type} {D : Dynamics ι} {P : Guard ι} {Z : Set Row}
  {n k : ℕ} {w : Fin n → ι} {x : Plane} {e : ℝ}


def Stretch (D : Dynamics ι) (Z : Set Row) (L δ : ℝ) :=
  ∀ a z z', z ∈ Z → z' ∈ Z →
    dist (D.F a z) (D.F a z') ≤ L*dist z.2.2 z'.2.2 + δ

variable {L δ : ℝ}

theorem trail_growth (hL : 1 ≤ L) (hd : 0 ≤ δ)
    (hs : Stretch D Z L δ) {u v : ListOf n}
    (hu : Trail D P Z w u) (hv : Trail D P Z w v)
    (hx : dist (u 0).2.2 x ≤ e) (hy : dist (v 0).2.2 x ≤ e) (i : Fin (n+1)) :
    dist (u i).2.2 (v i).2.2 ≤ L^i.val * (2*e+i.val*δ) := by
  have hl := zero_le_one.trans hL
  induction i using Fin.induction with
  | zero =>
    simp only [Fin.val_zero,pow_zero,Nat.cast_zero,zero_mul,add_zero,one_mul,two_mul]
    exact (dist_triangle_right ..).trans (add_le_add hx hy)
  | succ i hi =>
    have hh := hs (w i) _ _ (hu.1 i.castSucc) (hv.1 i.castSucc)
    rw [(hu.2 i).2,(hv.2 i).2,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    apply le_trans hh
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hi hl) le_rfl)
    have ht := le_mul_of_one_le_left hd (one_le_pow₀ (n:=i.val+1) hL)
    simp only [show i.castSucc.val=i.val from rfl]
    rw [pow_succ] at ht ⊢
    linarith only [ht]

theorem endings_diam {w : Fin k → ι} (hL : 1 ≤ L) (hd : 0 ≤ δ)
    (hs : Stretch D Z L δ) (hk : k * δ ≤ e)
    (x : Plane) (y : Plane) (hy : y ∈ endings D P Z x e w)
    (z : Plane) (hz : z ∈ endings D P Z x e w) :
    dist y z ≤ 3*L^k*e := by
  obtain ⟨u,hu,hx,rfl⟩ := hy
  obtain ⟨v,hv,hy,rfl⟩ := hz
  apply le_trans (trail_growth hL hd hs hu hv hx hy (Fin.last k))
  simp only [Fin.val_last]
  have hl := zero_le_one.trans hL
  have ht := mul_le_mul_of_nonneg_left hk (pow_nonneg hl k)
  linarith only [ht]

theorem grid_cost (hL : 1 ≤ L) (k : ℕ) :
    (((⌊2*(3*L^k)⌋₊+1)^2 : ℕ) : ℝ) ≤ 49*(L^k)^2 := by
  have ht : 1 ≤ L^k := one_le_pow₀ hL
  have hh := Nat.floor_le (show 0 ≤ 2*(3*L^k) by linarith)
  push_cast
  apply le_trans (pow_le_pow_left₀ (by positivity)
    (show (⌊2*(3*L^k)⌋₊:ℝ)+1 ≤ 7*L^k by linarith) 2)
  exact le_of_eq (by ring)

theorem block_of_stretch [Fintype ι] {M A : ℝ} (he : 0 < e)
    (hL : 1 ≤ L) (hd : 0 ≤ δ) (hs : Stretch D Z L δ) (hk : 0 < k)
    (ht : k * δ ≤ e) (hm : 0 ≤ M) (ha : 1 ≤ A)
    (hc : M * (49*(L^k)^2) ≤ A^k)
    (hw : ∀ x, ((observed D P Z x e k).card : ℝ) ≤ M) :
    Block D P Z e k ((⌊2*(3*L^k)⌋₊+1)^2) M A :=
  ⟨hk,hm,ha,(mul_le_mul_of_nonneg_left (grid_cost hL k) hm).trans hc,hw,
    fun x w => plane_net he (endings_diam (w:=w) hL hd hs ht x)⟩

#print axioms block_of_stretch

end MAIS.CoinLine.Parity.History
end

/-! Uniformity for a fixed finite block follows from compactness,
without assuming a uniform initial-cell radius as η varies. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset Filter
open scoped Classical Topology
variable {ι : Type} {D : Dynamics ι} {P : Guard ι} {Z : Set Row}
  {n k : ℕ} {w : Fin n → ι} {x : Plane} {e : ℝ}


def starts (D : Dynamics ι) (P : Guard ι) (w : Fin n → ι) :=
  {u : Row | ∃ z : ListOf n, Trail D P (slab D) w z ∧ z 0 = u}

theorem starts_compact (hs : IsCompact (slab D))
    (hi : ∀ i, ContinuousOn (History.image D i) (slab D))
    (hp : ∀ i, IsClosed {u : Row | P i u}) (w : Fin n → ι) :
    IsCompact (starts D P w) := by
  let S := {z : ListOf n | ∀ i, z i ∈ slab D}
  have hS : IsCompact S := isCompact_pi_infinite (fun _ => hs)
  let E := {z : ListOf n | Trail D P (slab D) w z}
  have hE : IsCompact E := by
    let F (i : Fin n) := S ∩ {z : ListOf n | P (w i) (z i.castSucc) ∧
        z i.succ = History.image D (w i) (z i.castSucc)}
    have he : E = S ∩ ⋂ i : Fin n, F i := by
      ext z
      simp only [E,F,Trail,Set.mem_setOf,Set.mem_inter_iff,Set.mem_iInter]
      exact ⟨fun h => ⟨h.1,fun i => ⟨h.1,h.2 i⟩⟩,fun h => ⟨h.1,fun i => (h.2 i).2⟩⟩
    rw [he]
    apply hS.inter_right
    apply isClosed_iInter
    intro i
    have hgate : IsClosed {z : ListOf n | P (w i) (z i.castSucc)} :=
      (hp _).preimage (continuous_apply i.castSucc)
    have hcont : ContinuousOn (fun z : ListOf n => History.image D (w i) (z i.castSucc)) S :=
      (hi _).comp (continuous_apply _).continuousOn (fun _ hz => hz _)
    have hstep := hS.isClosed.isClosed_eq (continuous_apply i.succ).continuousOn hcont
    simpa only [F,Set.setOf_and,Set.inter_left_comm,Set.inter_assoc,Set.inter_comm]
      using hgate.inter hstep
  have he : starts D P w = (fun z : ListOf n => z 0) '' E :=
    Set.ext (fun _ => ⟨fun ⟨z,hz,e⟩ => ⟨z,hz,e⟩,fun ⟨z,hz,e⟩ => ⟨z,hz,e⟩⟩)
  rw [he]
  exact hE.image (continuous_apply _)

variable [Fintype ι]

def nearby (D : Dynamics ι) (P : Guard ι) (k : ℕ) (u : Row) (e : ℝ) :=
  Finset.univ.filter fun w : Fin k → ι => ∃ z ∈ starts D P w, dist z u ≤ e

def pointWords (D : Dynamics ι) (P : Guard ι) (k : ℕ) (u : Row) :=
  Finset.univ.filter fun w : Fin k → ι => u ∈ starts D P w

theorem nearby_point (h : ∀ w : Fin k → ι, IsClosed (starts D P w)) (u : Row) :
    ∀ᶠ v : ℝ × Row in 𝓝 (0,u), nearby D P k v.2 v.1 ⊆ pointWords D P k u := by
  have hh : ∀ w : Fin k → ι, ∀ᶠ v : ℝ × Row in 𝓝 (0,u),
      w ∈ nearby D P k v.2 v.1 → w ∈ pointWords D P k u := by
    intro w
    by_cases hu : u ∈ starts D P w
    · exact Eventually.of_forall fun _ _ => Finset.mem_filter.mpr ⟨mem_univ _,hu⟩
    obtain ⟨d,hd,hb⟩ := Metric.isOpen_iff.mp (h w).isOpen_compl u hu
    have hc : Continuous (fun v : ℝ × Row => v.1+dist v.2 u) :=
      continuous_fst.add (continuous_snd.dist continuous_const)
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
      (show ((0:ℝ),u).1+dist ((0:ℝ),u).2 u < d by simpa))] with v hv hw
    obtain ⟨z,hz,he⟩ := (Finset.mem_filter.mp hw).2
    exact (hb (show z ∈ ball u d from (dist_triangle z v.2 u).trans_lt
      ((add_le_add_right he _).trans_lt hv)) hz).elim
  exact (eventually_all.mpr hh).mono (fun _ hv w hw => hv w hw)

theorem nearby_compact (h : ∀ w : Fin k → ι, IsClosed (starts D P w))
    {S : Set Row} (hs : IsCompact S) {M : ℝ}
    (hw : ∀ u ∈ S, ((pointWords D P k u).card : ℝ) ≤ M) :
    ∃ e > (0 : ℝ), ∀ u ∈ S, ((nearby D P k u e).card : ℝ) ≤ M := by
  have hg : ∀ᶠ e : ℝ in 𝓝 0, ∀ u ∈ S, ((nearby D P k u e).card : ℝ) ≤ M := by
    apply hs.eventually_forall_of_forall_eventually
    intro u hu
    exact (nearby_point h u).mono (fun _ hv => (Nat.cast_le.mpr (Finset.card_le_card hv)).trans (hw u hu))
  exact ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and
    (hg.filter_mono nhdsWithin_le_nhds)).exists

end MAIS.CoinLine.Parity.History
end

/-! Compact zero-amplitude multiplicity controls all strict and weak
words in a *single* thickened parameter band. Used for both the mesh
count and the closed polygon transport. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset Filter
open scoped Classical Topology
variable {ι : Type} {D : Dynamics ι} {P : Guard ι} {Z : Set Row}
  {n k : ℕ} {w : Fin n → ι} {x : Plane} {e : ℝ}

variable [Fintype ι] {s d M : ℝ} {W : Guard ι}

def collar (D : Dynamics ι) (s d : ℝ) :=
  {v : Row | v ∈ slab D ∧ v.1 ≤ d ∧ dist v.2.1 s ≤ d}

theorem observed_mono (hz : Z ⊆ slab D) {W : Guard ι}
    (h : ∀ a v, v ∈ slab D → P a v → W a v) :
    observed D P Z x e k ⊆ observed D W Z x e k := by
  intro w hw
  obtain ⟨z,ht,hd⟩ := observed_iff.mp hw
  exact observed_iff.mpr ⟨z,⟨ht.1,fun i => ⟨h _ _ (hz (ht.1 _)) (ht.2 i).1,
    (ht.2 i).2⟩⟩,hd⟩

theorem observed_collar (hm : 0 ≤ M)
    (h : ∀ x ∈ D.box, ((nearby D W k (0,s,x) d).card : ℝ) ≤ M)
    (hz : Z ⊆ collar D s d) (x : Plane) :
    ((observed D W Z x (d/2) k).card : ℝ) ≤ M := by
  by_cases hc : (observed D W Z x (d/2) k).Nonempty
  · obtain ⟨w,hw⟩ := hc
    obtain ⟨z,ht,hd'⟩ := observed_iff.mp hw
    have hh := h (z 0).2.2 (hz (ht.1 0)).1.2.2
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hh
    intro v hv
    obtain ⟨u,hu,he⟩ := observed_iff.mp hv
    refine mem_filter.mpr ⟨mem_univ _,u 0,⟨u,⟨fun i => (hz (hu.1 i)).1,hu.2⟩,rfl⟩,?_⟩
    obtain ⟨hs,hr,hs'⟩ := hz (hu.1 0)
    rw [Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff,Real.dist_eq,sub_zero,
      abs_of_nonneg hs.1.1]
    exact ⟨hr,hs',(dist_triangle_right ..).trans ((add_le_add he hd').trans
      (le_of_eq (by ring)))⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hc,Finset.card_empty,Nat.cast_zero]
    exact hm

theorem fixed_square_count (hs : IsCompact (slab D))
    (hi : ∀ i, ContinuousOn (History.image D i) (slab D))
    (hp : ∀ i, IsClosed {u : Row | W i u})
    (hm : 0 ≤ M) (h : ∀ x ∈ D.box, ((pointWords D W k (0,s,x)).card : ℝ) ≤ M) :
    ∃ d > (0:ℝ), ∀ Z ⊆ collar D s d, ∀ x : Plane,
      ((observed D W Z x (d/2) k).card : ℝ) ≤ M := by
  let S := (fun x : Plane => ((0:ℝ),s,x)) '' D.box
  have hc : IsCompact S := D.compact.image (by fun_prop)
  have hb : ∀ u ∈ S, ((pointWords D W k u).card : ℝ) ≤ M := by
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  obtain ⟨d,hd,ht⟩ := nearby_compact (fun w => (starts_compact hs hi hp w).isClosed) hc hb
  exact ⟨d,hd,fun _ hz => observed_collar hm (fun x hx => ht _ ⟨x,hx,rfl⟩) hz⟩

theorem collar_stretch {L δ : ℝ} (hd : 0 < δ)
    (hs : s ∈ D.span) (hc : IsCompact (slab D))
    (hi : ∀ i, ContinuousOn (D.F i) (slab D))
    (hl : ∀ i x y, x ∈ D.box → y ∈ D.box →
      dist (D.F i (0,s,x)) (D.F i (0,s,y)) ≤ L * dist x y) :
    ∃ d > (0:ℝ), Stretch D (collar D s d) L δ := by
  have hh : ∀ i, ∃ d > (0:ℝ), ∀ x ∈ slab D, ∀ y ∈ slab D,
      dist x y ≤ d → dist (D.F i x) (D.F i y) < δ/2 := by
    intro i
    obtain ⟨d,hd',h⟩ := Metric.uniformContinuousOn_iff.mp
      (hc.uniformContinuousOn_of_continuous (hi i)) (δ/2) (by positivity)
    exact ⟨d/2,by positivity,fun x hx y hy hxy => h x hx y hy
      (hxy.trans_lt (by linarith only [hd']))⟩
  choose d hd' hd'' using hh
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i, e < d i :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hd' i))
  obtain ⟨e,he,h⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and hsmall).exists
  refine ⟨e,he,?_⟩
  intro i x y hx hy
  have hp (z : Row) (hz : z ∈ collar D s e) :
      dist (D.F i z) (D.F i (0,s,z.2.2)) < δ/2 := by
    refine hd'' i _ hz.1 _ ⟨⟨le_rfl,D.hR.le⟩,hs,hz.1.2.2⟩ (le_trans ?_ (h i).le)
    rw [Prod.dist_eq,Prod.dist_eq,dist_self,max_le_iff,max_le_iff,Real.dist_eq,sub_zero,
      abs_of_nonneg hz.1.1.1]
    exact ⟨hz.2.1,hz.2.2,he.le⟩
  have hp' := hp y hy
  rw [dist_comm] at hp'
  have h' := hl i _ _ hx.1.2.2 hy.1.2.2
  apply le_trans (dist_triangle _ (D.F i (0,s,x.2.2)) _)
  apply le_trans (add_le_add (hp x hx).le ((dist_triangle _ (D.F i (0,s,y.2.2)) _).trans
    (add_le_add h' hp'.le)))
  exact le_of_eq (by ring)

#print axioms fixed_square_count
#print axioms collar_stretch

end MAIS.CoinLine.Parity.History
