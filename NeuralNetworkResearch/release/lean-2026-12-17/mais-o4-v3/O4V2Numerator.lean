import O4V2Geometry
/-! The true product integral multiplied by the single common D. The one
additional own diagonal per row and *one* Gram entry per unordered pair
suffice. We use the population law, without approximation. -/
open scoped BigOperators Classical
open MvPolynomial
namespace MAIS.O4.V2.Cells
noncomputable section
open Decision Physical QR
variable {κ ι : Type} {n m : ℕ}

@[simp] theorem val_sum {Z : Type} (θ : κ → ℝ) (x : ι → ℝ) (s : Finset Z) (p : Z → P κ ι) :
    val (∑ i ∈ s, p i) θ x = ∑ i ∈ s, val (p i) θ x := by
  simp only [val,atθ,map_sum]

@[simp] theorem val_prod {Z : Type} (θ : κ → ℝ) (x : ι → ℝ) (s : Finset Z) (p : Z → P κ ι) :
    val (∏ i ∈ s, p i) θ x = ∏ i ∈ s, val (p i) θ x := by
  simp only [val,atθ,map_prod]

theorem pdeg {Z : Type} (s : Finset Z) (p : Z → P κ ι) (h : ∀ i, (p i).totalDegree ≤ 2) :
    (∏ i ∈ s, p i).totalDegree ≤ s.card * 2 := by
  exact (totalDegree_finset_prod s p).trans ((Finset.sum_le_sum (s:=s)
    (fun i _ => h i)).trans_eq (by simp))

def rowD (a : Fin m → P κ ι) (i : Fin m) : P κ ι := (∏ j, a j) * a i

theorem rd_deg (a : Fin m → P κ ι) (ha : ∀ i, (a i).totalDegree ≤ 2) (i : Fin m) :
    (rowD a i).totalDegree ≤ 2*m+2 := by
  unfold rowD
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (ha i))
  simpa only [Finset.card_univ,Fintype.card_fin,mul_comm] using pdeg Finset.univ a ha

theorem row_ne (a : Fin m → P κ ι) (i : Fin m) (θ : κ → ℝ) (x : ι → ℝ)
    (h : val (rowD a i) θ x ≠ 0) : ∀ j, vec a θ x j ≠ 0 := by
  simp only [rowD,val_mul,val_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.mem_univ,
    forall_true_left] at h
  exact h.1

theorem row (s : K κ) (a : Fin m → P κ ι) (ha : ∀ i, (a i).totalDegree ≤ 2)
    (b : P κ ι) (hb : b.totalDegree ≤ 2) (i : Fin m) :
    ∃ f : Fn κ ι, Piece (2*m+6) f ∧ ∀ θ x, good s a θ x →
      f θ x = val (rowD a i) θ x * ( (1-aeval θ s)/3 -
        2 * Rank.mixed (aeval θ s) (vec a θ x) (val b θ x) i +
        Rank.moment (aeval θ s) 2 (vec a θ x) (val b θ x)) := by
  obtain ⟨u,hu,eu⟩ := moment s a ha b hb 2 le_rfl
  obtain ⟨v,hv,ev⟩ := mixed s a ha b hb i
  let r : K κ := (1-s)*rat κ (1/3)
  have h0 := ((atom _ (rd_deg a ha i)).scale r).mono (show 2*m+2 ≤ 2*m+6 by omega)
  have h1 := (hv.scale (rat κ 2)).mono (show 2*m+4 ≤ 2*m+6 by omega)
  have h2 := hu.mul_to (atom _ (ha i)) (c:=2*m+6) (by omega)
  refine ⟨_,(h0.sub h1).add h2,fun θ x hx => ?_⟩
  rw [eu θ x hx, ev θ x hx]
  simp only [r,map_mul,map_sub,map_one,eval_rat,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,
    rowD,val_mul,val_prod,vec]
  ring

def entry (κ : Type) (r : Fin n) (j : Fin m) : P κ (Coord n m) :=
  if h : r.val ≤ j.val then X (.inl ⟨(r,j),h⟩) else 0
def gram (κ : Type) (n : ℕ) (i j : Fin m) : P κ (Coord n m) :=
  ∑ r, entry κ r i * entry κ r j
def common (κ : Type) (n m : ℕ) : P κ (Coord n m) :=
  (∏ z ∈ tri m, gram κ n z.1 z.2) * ∏ i, gram κ n i i
def locate (i j : Fin m) : Pair m := if i ≤ j then (i,j) else (j,i)
def image (i : Fin m) := Finset.univ.image (locate i)
def rest (κ : Type) (n : ℕ) (i : Fin m) : P κ (Coord n m) :=
  (∏ z ∈ tri m \ image i, gram κ n z.1 z.2) * ∏ j ∈ Finset.univ.erase i, gram κ n j j

theorem entry_deg (κ : Type) (r : Fin n) (j : Fin m) : (entry κ r j).totalDegree ≤ 1 := by
  unfold entry; split <;> simp
theorem gram_deg (κ : Type) (n : ℕ) (i j : Fin m) : (gram κ n i j).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le; intro r _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (entry_deg _ _ _) (entry_deg _ _ _))

theorem common_deg (κ : Type) (n m : ℕ) : (common κ n m).totalDegree ≤ T m := by
  have h := tri_card m
  refine (totalDegree_mul _ _).trans ((Nat.add_le_add
    (pdeg (tri m) (fun z => gram κ n z.1 z.2) (fun z => gram_deg κ n _ _))
    (pdeg Finset.univ (fun j : Fin m => gram κ n j j) (fun j => gram_deg κ n _ _))).trans ?_)
  simp only [Finset.card_univ,Fintype.card_fin]; omega

@[simp] theorem entry_val (θ : κ → ℝ) (x : Coord n m → ℝ) (r : Fin n) (j : Fin m) :
    val (entry κ r j) θ x = (ofChart x).1 r j := by
  by_cases h : r.val ≤ j.val <;> simp [ofChart,entry,h]
@[simp] theorem gram_val (θ : κ → ℝ) (x : Coord n m → ℝ) (i j : Fin m) :
    val (gram κ n i j) θ x = G (ofChart x) i j := by
  simp only [gram,val_sum,val_mul,entry_val,G,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply]
@[simp] theorem common_val (θ : κ → ℝ) (x : Coord n m → ℝ) :
    val (common κ n m) θ x = D (ofChart x) := by
  simp only [common,val_prod,val_mul,gram_val,D]

theorem inj (i : Fin m) : Function.Injective (locate i) := by
  intro j l h
  unfold locate at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> grind
theorem subset (i : Fin m) : image i ⊆ tri m := by
  intro z hz
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
  by_cases h : i ≤ j
  · simp [tri,locate,h]
  · simp [tri,locate,h,(lt_of_not_ge h).le]

theorem factor (κ : Type) (n : ℕ) (i : Fin m) :
    rest κ n i * rowD (gram κ n i) i = common κ n m := by
  have h : ∏ z ∈ image i, gram κ n z.1 z.2 = ∏ j, gram κ n i j := by
    rw [image,Finset.prod_image (inj i).injOn]
    apply Finset.prod_congr rfl
    intro j _
    unfold locate
    split
    · rfl
    · simp [gram,mul_comm]
  rw [rest,rowD,common,← h,mul_mul_mul_comm,Finset.prod_sdiff (subset i),
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem rest_deg (κ : Type) (n : ℕ) (i : Fin m) :
    (rest κ n i).totalDegree + (2*m+6) ≤ T m+4 := by
  have he : (image i).card = m := by rw [image,Finset.card_image_of_injective _ (inj i)]; simp
  have h := Finset.card_le_card (subset i)
  have ht := tri_card m
  have hi := i.isLt
  unfold rest
  have ha := (totalDegree_mul _ _).trans (Nat.add_le_add
    (pdeg (tri m \ image i) (fun z => gram κ n z.1 z.2) (fun _ => gram_deg _ _ _ _))
    (pdeg (Finset.univ.erase i) (fun j => gram κ n j j) (fun _ => gram_deg _ _ _ _)))
  rw [Finset.card_sdiff_of_subset (subset i),he,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin] at ha
  refine (Nat.add_le_add_right ha _).trans ?_; omega

theorem numerator (s : K κ) (n m : ℕ) : ∃ f : Fn κ (Coord n m), Piece (T m+4) f ∧
    ∀ θ x, 0 ≤ aeval θ s → aeval θ s ≤ 1 → D (ofChart x) ≠ 0 →
      f θ x = D (ofChart x) * Rank.objective (aeval θ s) (ofChart x) := by
  let b : Fin m → P κ (Coord n m) := fun i => X (.inr i)
  choose f hf he using fun i : Fin m =>
    row s (gram κ n i) (gram_deg κ n i) (b i) (by simp [b]) i
  let g := fun i : Fin m => fun θ x => val (rest κ n i) θ x * f i θ x
  have hp (i : Fin m) : Piece (T m + 4) (g i) :=
    (atom _ le_rfl).mul_to (hf i) (rest_deg κ n i)
  refine ⟨_,Piece.sum Finset.univ g (fun i _ => hp i),fun θ x hs hu hd => ?_⟩
  rw [Rank.objective,Rank.tied_total,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hh : val (rest κ n i) θ x * val (rowD (gram κ n i) i) θ x = D (ofChart x) := by
    rw [← val_mul,factor,common_val]
  have hx : good s (gram κ n i) θ x := ⟨hs,hu,row_ne _ i θ x
    (right_ne_zero_of_mul (hh.trans_ne hd))⟩
  have ha : vec (gram κ n i) θ x =
      (Matrix.transpose (ofChart x).1 * Matrix.of (ofChart x).1) i := by
    funext j; rw [vec,gram_val]; rfl
  have hb : val (b i) θ x = (ofChart x).2 i := by rw [show b i = X (.inr i) by rfl,val_X]; rfl
  unfold g
  rw [he i θ x hx,← mul_assoc,hh,ha,hb,Rank.row,Rank.err_exact hs hu]
  rfl
#print axioms factor
#print axioms rest_deg
#print axioms numerator
end
end MAIS.O4.V2.Cells
/-! Symbolic polynomials for the signed objective minus its highest power.
At every point with D nonzero, their guards cover ties and supply genuine
partial derivatives for the exact clipped objective. -/
open scoped BigOperators Classical Topology
open Set Filter MvPolynomial
namespace MAIS.O4.V2.Cells
noncomputable section
open Decision Physical QR
variable {κ ι : Type} {n m : ℕ}

def sphere (q : K κ) (n m : ℕ) : P κ (Coord n m) :=
  C (rat κ (1+16*(m:ℚ)/3+(m:ℚ)*(1+16*m/3)^2)) + C (-(q^2)) *
    ((∑ i, ∑ r, (entry κ r i)^2) + ∑ i, (X (.inr i))^2)

def slack (h δ : K κ) (n : ℕ) (z : Edge m) : P κ (Coord n m) :=
  C h * gram κ n z.val.1 z.val.1 * gram κ n z.val.2 z.val.2 +
    -(gram κ n z.val.1 z.val.2)^2 + C δ

theorem sphere_deg (q : K κ) (n m : ℕ) : (sphere q n m).totalDegree ≤ 2 := by
  unfold sphere
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · apply totalDegree_finsetSum_le
    intro i _
    apply totalDegree_finsetSum_le
    intro r _
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (entry_deg _ _ _))
  · apply totalDegree_finsetSum_le
    intro i _
    simp

theorem slack_deg (h δ : K κ) (n : ℕ) (z : Edge m) : (-(slack h δ n z)).totalDegree ≤ 4 := by
  unfold slack
  simp only [totalDegree_neg]
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_C _).le (gram_deg _ _ _ _)))
      (gram_deg _ _ _ _))
  · rw [totalDegree_neg]; exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (gram_deg _ _ _ _))

theorem sphere_val (q : K κ) (θ : κ → ℝ) (x : Coord n m → ℝ) :
    val (sphere q n m) θ x = R (aeval θ q) (ofChart x) := by
  simp only [sphere,val_add,val_neg,val_mul,val_pow,val_C,val_sum,val_X,entry_val,eval_rat,map_neg,map_pow,
    R,radius,Matrix.of_apply]
  push_cast
  dsimp only [ofChart]
  ring

theorem slack_val (h δ : K κ) (θ : κ → ℝ) (x : Coord n m → ℝ) (z : Edge m) :
    val (slack h δ n z) θ x = F (aeval θ h) z (ofChart x) + aeval θ δ := by
  simp only [slack,val_add,val_mul,val_neg,val_pow,val_C,gram_val,F,sub_eq_add_neg]

def fee (h δ : K κ) (n m : ℕ) : Fn κ (Coord n m) := fun θ x =>
  Witness.penalty (F (aeval θ h)) (aeval θ δ) (ofChart x)

theorem fee_piece (h δ : K κ) (n m : ℕ) : Piece 8 (fee h δ n m) := by
  let f : Edge m → Fn κ (Coord n m) := fun z θ x => (max 0 (val (-slack h δ n z) θ x))^2
  have hf (z : Edge m) : Piece 8 (f z) := clip _ (slack_deg h δ n z) le_rfl
  have he : fee h δ n m = fun θ x => ∑ z, f z θ x := by
    funext θ x
    apply Finset.sum_congr rfl
    intro z _
    rw [show f z θ x = (max 0 (val (-slack h δ n z) θ x))^2 by rfl,val_neg,slack_val]
    generalize F (aeval θ h) z (ofChart x) + aeval θ δ = v
    rcases le_total 0 v with hx | hx
    · rw [min_eq_left hx,max_eq_left (neg_nonpos.mpr hx)]
    · rw [min_eq_right hx,max_eq_right (neg_nonneg.mpr hx),neg_sq]
  rw [he]
  exact Piece.sum _ f (fun z _ => hf z)

def base (q h y δ : ℝ) (s : Bool) (x : Coord n m → ℝ) : ℝ :=
  δ * (Witness.sign s * D (ofChart x)) * R q (ofChart x) *
    (y+δ-Rank.objective (1-q) (ofChart x)) -
    Witness.penalty (F h) δ (ofChart x)

def side (κ : Type) (s : Bool) : K κ := if s then 1 else -1
@[simp] theorem side_val (θ : κ → ℝ) (s : Bool) :
    aeval θ (side κ s) = Witness.sign s := by cases s <;> simp [side,Witness.sign]

theorem model (q h y δ : K κ) (s : Bool) (n m : ℕ) (hm : 0 < m) :
    ∃ f : Fn κ (Coord n m), Piece (T m+6) f ∧
    ∀ θ x, 0 < aeval θ q → aeval θ q < 1 → D (ofChart x) ≠ 0 →
      f θ x = base (aeval θ q) (aeval θ h) (aeval θ y) (aeval θ δ) s x := by
  have ht : 8 ≤ T m+6 := by unfold T; nlinarith
  obtain ⟨f,hf,he⟩ := numerator (1-q) n m
  have hd := ((atom _ (common_deg κ n m)).scale (y+δ)).mono (Nat.le_add_right _ 4)
  have hp := ((hd.sub hf).mul_to (atom _ (sphere_deg q n m)) (c:=T m+6) (by omega)).scale
    (δ*side κ s)
  refine ⟨_,hp.sub ((fee_piece h δ n m).mono ht),fun θ x hq hq' hx => ?_⟩
  rw [he θ x (by rw [map_sub,map_one]; linarith) (by rw [map_sub,map_one]; linarith) hx,
    map_sub,map_one,map_mul,side_val,map_add,sphere_val,common_val]
  unfold base fee
  ring

theorem valid_patch (q h y δ : K κ) (s : Bool) (n m : ℕ) (hm : 0 < m) :
    ∃ cs : Finset (Leaf κ (Coord n m)), (∀ c ∈ cs, c.body.totalDegree ≤ T m+6) ∧
    (∀ θ x, ∃ c ∈ cs, active c θ x) ∧
    ∀ θ x, 0 < aeval θ q → aeval θ q < 1 → D (ofChart x) ≠ 0 → ∀ c ∈ cs,
      active c θ x →
      exactAt (fun θ x => base (aeval θ q) (aeval θ h) (aeval θ y) (aeval θ δ) s x)
        c.body θ x := by
  obtain ⟨f,⟨cs,cover,hc⟩,h⟩ := model q h y δ s n m hm
  refine ⟨cs,fun c hm => (hc c hm).1,cover,fun θ x hq hq' hd c hmem ha => ?_⟩
  have hx := (hc c hmem).2 θ x ha
  refine ⟨(h θ x hq hq' hd).symm.trans hx.1,fun i => (hx.2 i).congr_of_eventuallyEq ?_⟩
  have ht := ((DC.comp ofC).comp (Patch.vis_cont x i)).continuousAt (x:=0)
  have hn : (D ∘ ofChart ∘ Patch.visit x i) 0 ≠ 0 := by simpa
  filter_upwards [ht.eventually (eventually_ne_nhds hn)] with t hne
  exact (h _ _ hq hq' hne).symm

#print axioms sphere_val
#print axioms fee_piece
#print axioms model
#print axioms valid_patch
end
end MAIS.O4.V2.Cells
