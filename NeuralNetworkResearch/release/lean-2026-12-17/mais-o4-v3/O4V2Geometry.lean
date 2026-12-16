import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import O4V2Physical
import O4V2Producer
/-! Finite polynomial pieces with weak polynomial guards. Active pieces
supply not just the value but each directional derivative, even at ties.
No differentiability hypothesis on a black-box optimizer is used. -/
open scoped BigOperators Classical Topology
open Set Filter MvPolynomial
namespace MAIS.O4.V2.Cells
noncomputable section
open Decision Patch
variable {κ ι : Type}
abbrev Fn (κ ι : Type) := (κ → ℝ) → (ι → ℝ) → ℝ

def atθ (θ : κ → ℝ) (p : P κ ι) : Diamond.Poly ι :=
  MvPolynomial.map (aeval θ : K κ →ₐ[ℚ] ℝ).toRingHom p

def val (p : P κ ι) : Fn κ ι := fun θ x => aeval x (atθ θ p)

@[simp] theorem atθ_add (θ : κ → ℝ) (p q : P κ ι) : atθ θ (p+q) = atθ θ p + atθ θ q :=
  map_add _ _ _
@[simp] theorem atθ_mul (θ : κ → ℝ) (p q : P κ ι) : atθ θ (p*q) = atθ θ p * atθ θ q :=
  map_mul _ _ _
@[simp] theorem atθ_pow (θ : κ → ℝ) (p : P κ ι) (k : ℕ) :
    atθ θ (p^k) = (atθ θ p)^k := map_pow _ _ _
@[simp] theorem atθ_neg (θ : κ → ℝ) (p : P κ ι) : atθ θ (-p) = -atθ θ p := map_neg _ _
@[simp] theorem atθ_zero (θ : κ → ℝ) : atθ θ (0 : P κ ι) = 0 := map_zero _
@[simp] theorem val_add (θ : κ → ℝ) (x : ι → ℝ) (p q : P κ ι) :
    val (p+q) θ x = val p θ x + val q θ x := by simp [val]
@[simp] theorem val_mul (θ : κ → ℝ) (x : ι → ℝ) (p q : P κ ι) :
    val (p*q) θ x = val p θ x * val q θ x := by simp [val]
@[simp] theorem val_pow (θ : κ → ℝ) (x : ι → ℝ) (p : P κ ι) (k : ℕ) :
    val (p^k) θ x = (val p θ x)^k := by simp [val]
@[simp] theorem val_neg (θ : κ → ℝ) (x : ι → ℝ) (p : P κ ι) :
    val (-p) θ x = -val p θ x := by simp [val]
@[simp] theorem val_zero (θ : κ → ℝ) (x : ι → ℝ) :
    val (0:P κ ι) θ x = 0 := by simp [val]
@[simp] theorem val_C (θ : κ → ℝ) (x : ι → ℝ) (u : K κ) :
    val (C u) θ x = aeval θ u := by
  rw [val,atθ,map_C,aeval_C,Algebra.algebraMap_self_apply]; rfl
@[simp] theorem val_X (θ : κ → ℝ) (x : ι → ℝ) (i : ι) :
    val (X i) θ x = x i := by simp [val,atθ]

structure Leaf (κ ι : Type) where
  body : P κ ι
  guards : List (P κ ι)

def active (c : Leaf κ ι) (θ : κ → ℝ) (x : ι → ℝ) := ∀ g ∈ c.guards, 0 ≤ val g θ x

def exactAt (f : Fn κ ι) (p : P κ ι) (θ : κ → ℝ) (x : ι → ℝ) :=
  f θ x = val p θ x ∧ ∀ i, HasDerivAt (fun t => f θ (visit x i t))
    (aeval x (pderiv i (atθ θ p))) 0

def Piece (d : ℕ) (f : Fn κ ι) := ∃ cs : Finset (Leaf κ ι),
  (∀ θ x, ∃ c ∈ cs, active c θ x) ∧ ∀ c ∈ cs,
    c.body.totalDegree ≤ d ∧ ∀ θ x, active c θ x → exactAt f c.body θ x

variable {d e : ℕ} {f g : Fn κ ι}
theorem atom (p : P κ ι) (hd : p.totalDegree ≤ d) : Piece d (val p) := by
  refine ⟨{⟨p,[]⟩},fun _ _ => ⟨_,Finset.mem_singleton_self _,by simp [active]⟩,?_⟩
  intro c hc
  obtain rfl := Finset.mem_singleton.mp hc
  exact ⟨hd,fun θ x _ => ⟨rfl,fun i => partial_eval x i (atθ θ p)⟩⟩

theorem Piece.mono (hf : Piece d f) (h : d ≤ e) : Piece e f := by
  obtain ⟨s,hc,he⟩ := hf
  exact ⟨s,hc,fun c hc => ⟨(he c hc).1.trans h,(he c hc).2⟩⟩

theorem Piece.bin {d' : ℕ} (hf : Piece d f) (hg : Piece e g) (fn : ℝ → ℝ → ℝ)
    (op : P κ ι → P κ ι → P κ ι)
    (hd : ∀ (p q : P κ ι), p.totalDegree ≤ d → q.totalDegree ≤ e → (op p q).totalDegree ≤ d')
    (h : ∀ θ x p q, exactAt f p θ x → exactAt g q θ x →
      exactAt (fun θ x => fn (f θ x) (g θ x)) (op p q) θ x) :
    Piece d' (fun θ x => fn (f θ x) (g θ x)) := by
  obtain ⟨s,hc,he⟩ := hf
  obtain ⟨u,ha,hb⟩ := hg
  let z : Leaf κ ι × Leaf κ ι → Leaf κ ι :=
    fun v => ⟨op v.1.body v.2.body, v.1.guards ++ v.2.guards⟩
  have hz (c b : Leaf κ ι) (θ x) : active (z (c,b)) θ x ↔ active c θ x ∧ active b θ x := by
    simp only [active,z,List.mem_append,or_imp,forall_and]
  refine ⟨(s ×ˢ u).image z, fun θ x => ?_, ?_⟩
  · obtain ⟨c,H,G⟩ := hc θ x
    obtain ⟨b,K,L⟩ := ha θ x
    exact ⟨z (c,b),Finset.mem_image_of_mem z (Finset.mem_product.mpr ⟨H,K⟩),
      (hz c b θ x).mpr ⟨G,L⟩⟩
  · intro c H
    obtain ⟨⟨c,b⟩,hcb,rfl⟩ := Finset.mem_image.mp H
    obtain ⟨H,K⟩ := Finset.mem_product.mp hcb
    refine ⟨hd _ _ (he c H).1 (hb b K).1,fun θ x hx => ?_⟩
    obtain ⟨G,L⟩ := (hz c b θ x).mp hx
    exact h θ x _ _ ((he c H).2 θ x G) ((hb b K).2 θ x L)

theorem Piece.add (hf : Piece d f) (hg : Piece d g) :
    Piece d (fun θ x => f θ x + g θ x) := by
  apply hf.bin hg (· + ·) (· + ·) (fun p q a b => (totalDegree_add p q).trans (max_le a b))
  rintro θ x p q ⟨hp,dp⟩ ⟨hq,dq⟩
  refine ⟨by simp [hp,hq], fun i => ?_⟩
  simpa only [atθ_add,map_add] using (dp i).add (dq i)

theorem Piece.mul (hf : Piece d f) (hg : Piece e g) :
    Piece (d+e) (fun θ x => f θ x * g θ x) := by
  apply hf.bin hg (· * ·) (· * ·) (fun p q a b => (totalDegree_mul p q).trans (Nat.add_le_add a b))
  rintro θ x p q ⟨hp,dp⟩ ⟨hq,dq⟩
  refine ⟨by simp [hp,hq], fun i => ?_⟩
  simpa only [atθ_mul,pderiv_mul,map_add,map_mul,visit_zero,hp,hq,val] using (dp i).mul (dq i)

theorem Piece.scale (hf : Piece d f) (u : K κ) :
    Piece d (fun θ x => (aeval θ u) * f θ x) := by
  have h := (atom (C u : P κ ι) (totalDegree_C u).le).mul hf
  simpa only [Nat.zero_add,val_C] using h

theorem Piece.neg (hf : Piece d f) : Piece d (fun θ x => - f θ x) := by
  simpa using hf.scale (-1)

theorem Piece.sub (hf : Piece d f) (hg : Piece d g) :
    Piece d (fun θ x => f θ x - g θ x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Piece.sum {α : Type} (s : Finset α) (f : α → Fn κ ι) (hf : ∀ i ∈ s, Piece d (f i)) :
    Piece d (fun θ x => ∑ i ∈ s, f i θ x) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : Piece d (fun _ : κ → ℝ => fun _ : ι → ℝ => (0:ℝ)) := by
      simpa only [show val (0:P κ ι) = (fun _ _ => 0) by funext; exact val_zero _ _]
        using (atom (0:P κ ι) (d:=d) (by simp))
    simpa using h
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem clip_at_zero {p : ℝ → ℝ} {p' : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hp : HasDerivAt p p' 0) (h0 : p 0 = 0) :
    HasDerivAt (fun t => (max 0 (p t))^k) 0 0 := by
  have h : HasDerivAt (fun t => (p t)^k) 0 0 := by
    simpa [h0,zero_pow (by omega : k-1 ≠ 0)] using hp.pow k
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  intro s hs
  have hz := mem_of_mem_nhds hs
  have hh : ∀ᶠ t in 𝓝[≠] (0:ℝ), slope (fun t => p t ^ k) 0 t ∈ s := h hs
  change ∀ᶠ t in 𝓝[≠] (0:ℝ), slope (fun t => (max 0 (p t))^k) 0 t ∈ s
  filter_upwards [hh] with t ht
  change slope (fun t => p t ^ k) 0 t ∈ s at ht
  rcases le_total 0 (p t) with hp'|hp'
  · simpa [slope,h0,max_eq_right hp'] using ht
  · simpa [slope,h0,max_eq_left hp'] using hz

theorem clip_pos {p : ℝ → ℝ} {p' : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hp : HasDerivAt p p' 0) (h0 : 0 ≤ p 0) :
    HasDerivAt (fun t => (max 0 (p t))^k) ((k:ℝ) * p 0 ^ (k - 1) * p') 0 := by
  rcases h0.eq_or_lt with h|h
  · simpa [← h,zero_pow (by omega : k-1 ≠ 0)] using clip_at_zero hk hp h.symm
  · apply (hp.fun_pow k).congr_of_eventuallyEq
    filter_upwards [hp.continuousAt.eventually (lt_mem_nhds h)] with t ht
    rw [max_eq_right ht.le]

theorem clip_neg {p : ℝ → ℝ} {p' : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hp : HasDerivAt p p' 0) (h0 : p 0 ≤ 0) :
    HasDerivAt (fun t => (max 0 (p t))^k) 0 0 := by
  rcases h0.eq_or_lt with h|h
  · exact clip_at_zero hk hp h
  · apply (hasDerivAt_const (0:ℝ) ((0:ℝ)^k)).congr_of_eventuallyEq
    filter_upwards [hp.continuousAt.eventually (gt_mem_nhds h)] with t ht
    rw [max_eq_left ht.le]

theorem clip (p : P κ ι) (hp : p.totalDegree ≤ d) {k : ℕ} (hk : 2 ≤ k) :
    Piece (d*k) (fun θ x => (max 0 (val p θ x))^k) := by
  let l : Leaf κ ι := ⟨p^k,[p]⟩
  let r : Leaf κ ι := ⟨0,[-p]⟩
  have hl (θ x) : active l θ x ↔ 0 ≤ val p θ x := by simp [active,l]
  have hr (θ x) : active r θ x ↔ val p θ x ≤ 0 := by simp [active,r]
  have h (θ : κ → ℝ) (x : ι → ℝ) (i : ι) :
      HasDerivAt (fun t => val p θ (visit x i t)) (aeval x (pderiv i (atθ θ p))) 0 :=
    partial_eval _ _ _
  refine ⟨{l,r},fun θ x => ?_,fun c hc => ?_⟩
  · rcases le_total 0 (val p θ x) with h'|h'
    · exact ⟨l,by simp,(hl _ _).mpr h'⟩
    · exact ⟨r,by simp,(hr _ _).mpr h'⟩
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl
    · refine ⟨(totalDegree_pow p k).trans ?_,fun θ x ha => ?_⟩
      · nlinarith
      have h0 := (hl _ _).mp ha
      refine ⟨by simp [l,max_eq_right h0],fun i => ?_⟩
      simpa only [l,atθ_pow,pderiv_pow,map_mul,map_pow,map_natCast,visit_zero,val] using
        clip_pos hk (h θ x i) (by simpa using h0)
    · refine ⟨by simp [r],fun θ x ha => ?_⟩
      have h0 := (hr _ _).mp ha
      refine ⟨by simp [r,max_eq_left h0,zero_pow (by omega : k ≠ 0)],fun i => ?_⟩
      simpa only [r,atθ_zero,map_zero] using clip_neg hk (h θ x i) (by simpa using h0)
#print axioms Piece.mul
#print axioms Piece.scale
#print axioms Piece.sum
#print axioms clip
end
end MAIS.O4.V2.Cells
/-! Vertex branches for numerator moments. The sparse-uniform law has
a zero atom; its contribution is kept at every variable. We clear each
slope once and the own diagonal twice before tying. -/
open scoped BigOperators Classical
open MvPolynomial
namespace MAIS.O4.V2.Cells
noncomputable section
open Decision
variable {κ ι : Type} {m : ℕ}

theorem Piece.mul_to {d e c : ℕ} {f g : Fn κ ι} (hf : Piece d f) (hg : Piece e g)
    (hle : d+e ≤ c) : Piece c (fun θ x => f θ x * g θ x) := (hf.mul hg).mono hle

def vec (a : Fin m → P κ ι) (θ : κ → ℝ) (x : ι → ℝ) : Rank.X m := fun i => val (a i) θ x

def good (s : K κ) (a : Fin m → P κ ι) (θ : κ → ℝ) (x : ι → ℝ) :=
  0 ≤ aeval θ s ∧ aeval θ s ≤ 1 ∧ ∀ i, vec a θ x i ≠ 0

def rat (κ : Type) (r : ℚ) : K κ := C r

@[simp] theorem eval_rat (θ : κ → ℝ) (r : ℚ) : aeval θ (rat κ r) = (r : ℝ) := by simp [rat]

theorem moment (s : K κ) (a : Fin m → P κ ι) (ha : ∀ i, (a i).totalDegree ≤ 2)
    (b : P κ ι) (hb : b.totalDegree ≤ 2) (k : ℕ) (hk : 2 ≤ k) :
    ∃ f : Fn κ ι, Piece (2*m+2*k) f ∧ ∀ θ x, good s a θ x →
      f θ x = (∏ i, vec a θ x i) * Rank.moment (aeval θ s) k (vec a θ x) (val b θ x) := by
  induction m generalizing k b with
  | zero =>
    refine ⟨_, by simpa using clip b hb hk,fun θ x hx => ?_⟩
    rw [Rank.moment_zero hx.1 hx.2.1,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    rfl
  | succ m ih =>
    let i : Fin (m+1) := 0
    let t := a ∘ i.succAbove
    have ht : ∀ j, (t j).totalDegree ≤ 2 := fun _ => ha _
    have hc : (a i + b).totalDegree ≤ 2 := (totalDegree_add _ _).trans (max_le (ha i) hb)
    obtain ⟨u,hu,eu⟩ := ih t ht b hb k hk
    obtain ⟨v,hv,ev⟩ := ih t ht (a i + b) hc (k+1) (by omega)
    obtain ⟨w,hw,ew⟩ := ih t ht b hb (k+1) (by omega)
    let c : K κ := (1-s) * rat κ ((k:ℚ)+1)⁻¹
    have hf : Piece (2*(m+1)+2*k)
        (fun θ x => aeval θ s * (val (a i) θ x * u θ x) + aeval θ c * (v θ x - w θ x)) :=
      (((atom _ (ha i)).mul_to hu (c:=2*(m+1)+2*k) (by omega)).scale s).add
        (((hv.sub hw).scale c).mono (by omega))
    refine ⟨_,hf,fun θ x hx => ?_⟩
    have hx' : good s t θ x := ⟨hx.1,hx.2.1,fun j => hx.2.2 (i.succAbove j)⟩
    have hi : val (a i) θ x ≠ 0 := hx.2.2 i
    have hr : (k:ℝ)+1 ≠ 0 := by positivity
    rw [eu θ x hx',ev θ x hx',ew θ x hx',Rank.moment_step hx.1 hx.2.1 (by omega) _ _ i,
      if_neg (hx.2.2 i),Fin.prod_univ_succAbove (vec a θ x) i]
    simp only [c,map_mul,map_sub,map_one,eval_rat,Rat.cast_inv,Rat.cast_add,Rat.cast_natCast,
      Rat.cast_one,val_add,t,vec,Function.comp_def]
    field_simp
    ring!

theorem mixed (s : K κ) (a : Fin m → P κ ι) (ha : ∀ i, (a i).totalDegree ≤ 2)
    (b : P κ ι) (hb : b.totalDegree ≤ 2) (i : Fin m) :
    ∃ f : Fn κ ι, Piece (2*m+4) f ∧ ∀ θ x, good s a θ x →
      f θ x = (∏ j, vec a θ x j) * vec a θ x i *
        Rank.mixed (aeval θ s) (vec a θ x) (val b θ x) i := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    let t := a ∘ i.succAbove
    have ht : ∀ j, (t j).totalDegree ≤ 2 := fun _ => ha _
    have hc : (a i + b).totalDegree ≤ 2 := (totalDegree_add _ _).trans (max_le (ha i) hb)
    obtain ⟨u,hu,eu⟩ := moment s t ht (a i+b) hc 2 le_rfl
    obtain ⟨v,hv,ev⟩ := moment s t ht (a i+b) hc 3 (by decide)
    obtain ⟨w,hw,ew⟩ := moment s t ht b hb 3 (by decide)
    let c : K κ := (1-s) * rat κ (1/2)
    let r : K κ := (1-s) * rat κ (1/6)
    have hf : Piece (2*(m+1)+4)
        (fun θ x => aeval θ c * (val (a i) θ x * u θ x) - aeval θ r * (v θ x - w θ x)) :=
      (((atom _ (ha i)).mul_to hu (c:=2*(m+1)+4) (by omega)).scale c).sub
        (((hv.sub hw).scale r).mono (by omega))
    refine ⟨_,hf,fun θ x hx => ?_⟩
    have hx' : good s t θ x := ⟨hx.1,hx.2.1,fun j => hx.2.2 (i.succAbove j)⟩
    have hi : val (a i) θ x ≠ 0 := hx.2.2 i
    rw [eu θ x hx',ev θ x hx',ew θ x hx',Rank.mixed_step hx.1 hx.2.1,
      if_neg (hx.2.2 i),Fin.prod_univ_succAbove (vec a θ x) i]
    simp only [c,r,map_mul,map_sub,map_one,eval_rat,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,
      val_add,t,vec,Function.comp_def]
    field_simp
    ring!
#print axioms moment
#print axioms mixed
end
end MAIS.O4.V2.Cells
/-! The actual upper triangular chart, with no rank hypothesis on the
first n columns. The completion is orthogonal also at zero pivots. -/
open scoped BigOperators Classical Topology
open Filter Set InnerProductSpace
namespace MAIS.O4.V2.QR
noncomputable section
open Rank O4FirstCap Physical
variable {n m : ℕ}

abbrev Free (n m : ℕ) := {z : Fin n × Fin m // z.1.val ≤ z.2.val}
abbrev Coord (n m : ℕ) := Free n m ⊕ Fin m

def upper (p : Params n m) := ∀ (i : Fin n) (j : Fin m), j.val < i.val → p.1 i j = 0

def ofChart (x : Coord n m → ℝ) : Params n m :=
  (fun i j => if h : i.val ≤ j.val then x (.inl ⟨(i,j),h⟩) else 0,
   fun i => x (.inr i))

def toChart (p : Params n m) : Coord n m → ℝ :=
  Sum.elim (fun z => p.1 z.val.1 z.val.2) p.2

theorem to_of (x : Coord n m → ℝ) : toChart (ofChart x) = x := by
  funext i; rcases i with ⟨⟨i,j⟩,h⟩|j
  · change i.val ≤ j.val at h; simp [toChart,ofChart,h]
  · rfl

theorem of_to {p : Params n m} (hp : upper p) : ofChart (toChart p) = p := by
  refine Prod.ext ?_ rfl
  funext i j
  by_cases h : i.val ≤ j.val
  · simp [ofChart,toChart,h]
  · simp [ofChart,toChart,h,hp i j (lt_of_not_ge h)]

theorem ofC : Continuous (ofChart (n:=n) (m:=m)) := by
  unfold ofChart
  apply Continuous.prodMk
  · apply continuous_pi; intro i; apply continuous_pi; intro j
    by_cases h : i.val ≤ j.val <;> simp [h] <;> fun_prop
  · fun_prop

theorem toC : Continuous (toChart (n:=n) (m:=m)) := by
  apply continuous_pi; intro i; rcases i with i|i <;> simp [toChart] <;> fun_prop

theorem rotate (hm : n ≤ m) (W : Net n m) (b : Rank.X m) :
    ∃ U : Net n m, upper (n:=n) (m:=m) (U,b) ∧ U.transpose * U = W.transpose * W := by
  let v : Fin m → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 fun i => W i j
  let f := fun i : Fin n => v (Fin.castLE hm i)
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  let e := gramSchmidtOrthonormalBasis h f
  let U : Net n m := fun i j => e.repr (v j) i
  refine ⟨U,fun i j hji => ?_,?_⟩
  · let l : Fin n := ⟨j.val,lt_trans hji i.isLt⟩
    exact gramSchmidtOrthonormalBasis_inv_triangular' h f (show l < i from hji)
  · ext i j
    have he := e.repr.inner_map_map (v j) (v i)
    simp only [PiLp.inner_apply] at he
    simpa [v,Matrix.mul_apply,U,mul_comm] using he

theorem margin (hm : n ≤ m) {q c : ℝ} (hq : 0 < q) (hq' : q < 1) (hc : c ∈ Icc (0:ℝ) 1) :
    ∃ p : Params n m, upper p ∧ optimum (n:=n) (m:=m) (1-q) c p.1 p.2 ∧ 1 ≤ R q p := by
  obtain ⟨W,b,⟨hg,he⟩,hr⟩ := attain_inner n m hq hq' hc
  obtain ⟨U,hu,hh⟩ := rotate hm W b
  refine ⟨(U,b),hu,⟨?_,?_⟩,?_⟩
  · change gramCap U c
    simpa only [gramCap,hh] using hg
  · change tiedRisk (1-q) U b = _
    simpa only [tiedRisk,hh] using he
  · change 1 ≤ radius q U b
    have h (i : Fin m) : ∑ r, (U r i)^2 = ∑ r, (W r i)^2 := by
      simpa [Matrix.mul_apply,sq] using congrArg (fun M : Net m m => M i i) hh
    simpa only [radius,h] using hr

theorem ball {q : ℝ} (hq : 0 < q) : IsCompact {x : Coord n m → ℝ | 0 ≤ R q (ofChart x)} := by
  apply ((Physical.compact (n:=n) (m:=m) hq).image toC).of_isClosed_subset
    (isClosed_le continuous_const ((RC q).comp ofC))
  exact fun x hx => ⟨ofChart x,hx,to_of x⟩

theorem J_chart (x : Coord n m → ℝ) :
    J (ofChart x) = ∑ j, x j ^ (T m + 8) := by
  rw [J,Fintype.sum_sum_type]
  congr 1
  rw [Finset.sum_comm,← Fintype.sum_prod_type' (fun i j => (ofChart x).1 i j ^ (T m + 8))]
  let v := fun z : Fin n × Fin m => z.1.val ≤ z.2.val
  let a := fun z : Fin n × Fin m => (ofChart x).1 z.1 z.2 ^ (T m + 8)
  have he : ∑ z, a z = ∑ z ∈ Finset.univ.filter v, a z := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hv
    have hn : ¬ v z := by simpa using hv
    simp [a,ofChart,show ¬ z.1.val ≤ z.2.val from hn]
  rw [he,Finset.sum_subtype (Finset.univ.filter v) (by simp : ∀ z, z ∈ Finset.univ.filter v ↔ v z)]
  apply Finset.sum_congr rfl
  intro z _
  simp [a,ofChart,show z.val.1.val ≤ z.val.2.val from z.prop]

def condition (n m : ℕ) (q h y δ : ℝ) :=
  Witness.M (R q ∘ ofChart (n:=n) (m:=m)) (D ∘ ofChart) (objective (1-q) ∘ ofChart)
    (J ∘ ofChart) (fun z => F h z ∘ ofChart) y (T m) δ

theorem strict_chart (hn : 0 < n) (hm : n ≤ m) {q h y : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hh : h ∈ Icc (0:ℝ) 1) :
    frontier m n (1-q) (Real.sqrt h) ≤ y ↔
      ∀ᶠ δ in 𝓝[>] (0:ℝ), condition n m q h y δ := by
  have hs := sub_nonneg.mpr hq'.le
  have hu := sub_le_self (1:ℝ) hq.le
  have hc := (objective_continuous n m hs hu).comp ofC
  have hr : Real.sqrt h ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hh.2⟩
  have hw {δ : ℝ} (hd : 0 < δ) := Witness.signedMax _ _ _ _ _ y (T m) ((RC q).comp ofC)
    (DC.comp ofC) hc (JC.comp ofC) (fun z => (FC h z).comp ofC) (fun x => JN (ofChart x)) (ball hq) hd
  constructor
  · intro hy
    obtain ⟨p,up,⟨hg,he⟩,hb⟩ := margin hm hq hq' ⟨Real.sqrt_nonneg h,hr⟩
    let r : Fin n := ⟨0,hn⟩
    have hx : 0 < R q (tilt p r 0) := by rw [tilt_zero]; exact zero_lt_one.trans_le hb
    have hpath (δ : ℝ) : upper (tilt p r δ) := by
      intro i j hji
      have hi : i ≠ r := by intro hr'; subst i; simp [r] at hji
      simp [tilt,hi,up i j hji]
    have heq : ofChart ∘ (toChart ∘ tilt p r) = tilt p r := funext fun δ => of_to (hpath δ)
    have h' := Witness.fromPath (R q ∘ ofChart) (D ∘ ofChart) (objective (1-q) ∘ ofChart)
      (J ∘ ofChart) (fun z => F h z ∘ ofChart) y (T m) ((RC q).comp ofC) (JC.comp ofC)
      (toChart ∘ tilt p r) (toC.comp (tilt_cont p r))
    have hg' : ∀ᶠ δ in 𝓝[>] (0:ℝ), Witness.W (R q ∘ ofChart (n:=n) (m:=m)) (D ∘ ofChart)
        (objective (1-q) ∘ ofChart) (J ∘ ofChart) (fun z => F h z ∘ ofChart) y (T m) δ := by
      apply h'
      · simpa only [Function.comp_apply,of_to (hpath _)] using hx
      · rw [Function.comp_assoc,heq]; exact axis p r
      · simpa only [Function.comp_apply,of_to (hpath _)] using slack p r ((F_iff p hh.1).mpr hg)
      · simpa only [Function.comp_apply,of_to (hpath _)] using risk p r hs hu (he.trans_le hy)
    filter_upwards [eventually_mem_nhdsWithin,hg'] with δ hd hh'
    exact (hw hd).mp hh'
  · intro he
    have hz : ∀ᶠ δ in 𝓝[>] (0:ℝ), Witness.W (R q ∘ ofChart (n:=n) (m:=m)) (D ∘ ofChart)
        (objective (1-q) ∘ ofChart) (J ∘ ofChart) (fun z => F h z ∘ ofChart) y (T m) δ := by
      filter_upwards [eventually_mem_nhdsWithin,he] with δ hd hh'
      exact (hw hd).mpr hh'
    obtain ⟨x,_,hf,hl⟩ := Witness.limits _ _ _ _ _ y (T m) ((RC q).comp ofC)
      (DC.comp ofC) hc (JC.comp ofC) (fun z => (FC h z).comp ofC) (fun x => JN (ofChart x)) (ball hq) hz.frequently
    exact (cap_lower ((F_iff (ofChart x) hh.1).mp hf) (ofChart x).2).trans hl
#print axioms rotate
#print axioms margin
#print axioms J_chart
#print axioms strict_chart
end
end MAIS.O4.V2.QR
