import SpecialSeventh9
/-! EIGHT-FLAGS §2 row 1 uses a genuine intermediate degree 64.
The repeated square at degree 32 and an unequal product at the last
step are compared in the original register spaces, not a truncated circuit. -/
namespace MF25.ChapterSix.RealHistory
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps Submodule Module
open scoped Polynomial
noncomputable section
set_option maxRecDepth 4096
def firstBase : GateWord := [(32,32,64),(16,16,32),(8,8,16)]++e8s
def firstMiddle : GateWord := (32,32,48)::firstBase
def firstWord : GateWord := (48,16,56)::firstMiddle
private theorem sq_error {a k : ℕ} {V F : Reg} {D e} (rows : GateRows V D e)
    (h1 : (1:ℝ[X])∈F) (hc : Control F V) {f g X : ℝ[X]}
    (u : SameRow V a f) (v : SameRow V a g) (p : SameRow V a X)
    (cost : weight8 a + weight8 (previous D a) ≤ k) : f*g-X^2 ∈ F^k := by
  have d₁ := u.difference p rows
  have d₂ := v.difference p rows
  have f₁ := raised h1 (wmono d₁) (hc _ (V.sub_mem u.mem p.mem))
  have f₂ := raised h1 (wmono d₂) (hc _ (V.sub_mem v.mem p.mem))
  have g' := v.degree ▸ hc _ v.mem
  have X' := p.degree ▸ hc _ p.mem
  rw [show f*g-X^2=g*(f-X)+X*(g-X) by ring]
  exact (F^k).add_mem (product_level h1 g' f₁ cost) (product_level h1 X' f₂ cost)

private theorem degTopCancel {f g : ℝ[X]} {n : ℕ} (hn : 0<n)
    (F : f.Monic) (G : g.Monic) (df : f.natDegree=n) (dg : g.natDegree=n) :
    (f-g).natDegree<n := by
  by_cases hz : f-g=0
  · simpa [hz] using hn
  have he : f.degree=g.degree := by rw [degree_eq_natDegree F.ne_zero,degree_eq_natDegree G.ne_zero,df,dg]
  exact (natDegree_lt_natDegree hz (degree_sub_lt_left he F.ne_zero (F.trans G.symm))).trans_le df.le

private theorem inCap {V F : Reg} {m : ℕ} {x : ℝ[X]} (h1 : (1:ℝ[X])∈F)
    (hc : Control F V) (hx : x∈V) (hd : x.natDegree≤m) : x∈F^(weight8 m) :=
  raised h1 (wmono hd) (hc _ hx)

private theorem first48 {V F : Reg} (prev : GateHistory firstBase V)
    (h1 : (1:ℝ[X])∈F) (hc : Control F V) {A B f g u v Z : ℝ[X]}
    (hA : SameRow V 16 A) (hB : SameRow V 32 B)
    (U : SameRow V 32 u) (T : SameRow V 32 v) (uv : u*v∈V)
    (sf : SameRow V 32 f) (sg : SameRow V 32 g)
    (Zr : SameRow (augment V (f*g)) 48 Z) : Z-B*A∈F^5 := by
  obtain ⟨e,_,rows,_,_⟩ := prev.funded
  let L := (f-u)+(g-v)
  let J := (f-B)*(g-B)-(u-B)*(v-B)
  let q := f*g-u*v
  have e1 : q=B*L+J := by dsimp [q,J,L];ring
  have eq : augment V (f*g)=augment V q := augment_eq (show f*g-q∈V by dsimp [q];rw [sub_sub_cancel];exact uv)
  have old16 : previous (gatePivots firstBase) 32=16 := by decide
  have dS {x y : ℝ[X]} (hx : SameRow V 32 x) (hy : SameRow V 32 y) :
      (x-y).natDegree≤16 := old16 ▸ hx.difference hy rows
  have wS {x y : ℝ[X]} (hx : SameRow V 32 x) (hy : SameRow V 32 y) :
      x-y∈F^2 := @inCap V F 16 _ h1 hc (V.sub_mem hx.mem hy.mem) (dS hx hy)
  have dL : L.natDegree≤16 := (natDegree_add_le ..).trans (max_le (dS sf U) (dS sg T))
  have dJ : J.natDegree≤32 := (natDegree_sub_le ..).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add (dS sf hB) (dS sg hB)))
    (natDegree_mul_le.trans (Nat.add_le_add (dS U hB) (dS T hB))))
  have j4 : J∈F^4 := (F^4).sub_mem (product_level h1 (wS sf hB) (wS sg hB) (by decide))
    (product_level h1 (wS U hB) (wS T hB) (by decide))
  have dQ : q.natDegree≤48 := by
    rw [e1]
    exact (natDegree_add_le ..).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add hB.degree.le dL)) (by omega))
  obtain ⟨P,hP,c,ez⟩ := mem_augment.mp (eq ▸ Zr.mem)
  rw [smul_eq_C_mul] at ez
  have dP : P.natDegree≤48 := by
    rw [show P=Z-C c*q by rw [←ez,add_sub_cancel_right]]
    exact (natDegree_sub_le ..).trans (max_le Zr.degree.le ((natDegree_C_mul_le ..).trans dQ))
  have band32 : ∀ i∈gatePivots firstBase, i≤48→i≤32 := by decide
  have dP' : P.natDegree≤32 := by
    by_cases hz : P=0
    · simp [hz]
    exact band32 _ (rows.shape _ hP hz) dP
  let R := P + C c*J
  let S := C c*L-A
  have sV : S∈V := V.sub_mem (mul_C_mem _ (V.add_mem (V.sub_mem sf.mem U.mem) (V.sub_mem sg.mem T.mem))) hA.mem
  have dR : R.natDegree≤32 := (natDegree_add_le ..).trans (max_le dP' ((natDegree_C_mul_le ..).trans dJ))
  have r4 : R∈F^4 := (F^4).add_mem (@inCap V F 32 _ h1 hc hP dP') (mul_C_mem _ j4)
  have ea : Z-B*A=B*S+R := by rw [←ez,e1];dsimp [R,S];ring
  have ba : (B*A).natDegree=48 := by rw [hB.normal.natDegree_mul hA.normal,hB.degree,hA.degree]
  have dz := degTopCancel (by decide) Zr.normal (hB.normal.mul hA.normal) Zr.degree ba
  have ds : (B*S).natDegree≤47 := by
    rw [show B*S=(Z-B*A)-R by rw [ea,add_sub_cancel_right]]
    exact (natDegree_sub_le ..).trans (max_le (by omega) (by omega))
  have ds' : S.natDegree≤8 := by
    by_cases h0 : S=0
    · simp [h0]
    rw [natDegree_mul hB.normal.ne_zero h0,hB.degree] at ds
    have band8 : ∀ i∈gatePivots firstBase, i<16→i≤8 := by decide
    exact band8 _ (rows.shape _ sV h0) (by omega)
  rw [ea]
  exact (F^5).add_mem (product_level h1 (@inCap V F 32 _ h1 hc hB.mem hB.degree.le)
    (@inCap V F 8 _ h1 hc sV ds') (by decide)) (raised h1 (by decide : 4≤5) r4)

private theorem firstLast {F V : Reg} (hh : GateHistory firstBase V) (h1 : (1:ℝ[X])∈F) (hc : Control F V)
    {f g P G : ℝ[X]} (hf : GateInput V f) (hg : GateInput V g) (df : f.natDegree=32) (dg : g.natDegree=32)
    (hmid : GateHistory firstMiddle (augment V (f*g))) (hm : Control F (augment V (f*g)))
    (hP : GateInput (augment V (f*g)) P) (hG : GateInput (augment V (f*g)) G)
    (dp : P.natDegree=48) (dG : G.natDegree=16) (hn : P*G∉augment V (f*g))
    (pay : Funded (augment (augment V (f*g)) (P*G)) (insert 56 (gatePivots firstMiddle)) (gateSpent firstWord)) :
    Control F (augment (augment V (f*g)) (P*G)) := by
  let W := augment V (f*g)
  obtain ⟨e,_,old,_,_⟩ := hh.funded
  obtain ⟨b,_,mid,_,_⟩ := hmid.funded
  obtain ⟨w,_,nw,_,_⟩ := pay
  let A := e 16
  have hA : SameRow V 16 A := old.column (by decide)
  obtain ⟨u,v,U,T,holdB⟩ := old_pair 16 hh (by decide)
  let B := u*v
  have hB : SameRow V 32 B := ⟨holdB,U.normal.mul T.normal,U.product_degree T⟩
  obtain ⟨z,y,Z,Y,holdC⟩ := old_pair 32 hh (by decide)
  let Cc := z*y
  have hC : SameRow V 64 Cc := ⟨holdC,Z.normal.mul Y.normal,Z.product_degree Y⟩
  have b3 : B-A^2∈F^3 := sq_error old h1 hc U T hA (by decide)
  have c6 : Cc-B^2∈F^6 := sq_error old h1 hc Z Y hB (by decide)
  have h48 : SameRow W 48 P := ⟨hP.mem,hP.monic,dp⟩
  have Z5 := first48 hh h1 hc hA hB Z Y holdC ⟨hf.mem,hf.monic,df⟩ ⟨hg.mem,hg.monic,dg⟩ h48
  have h16 : SameRow W 16 G := ⟨hG.mem,hG.monic,dG⟩
  have am : SameRow W 16 A := ⟨old_mem hA.mem,hA.normal,hA.degree⟩
  have subA := h16.difference am mid
  have pp : previous (gatePivots firstMiddle) 16=8 := by decide
  rw [pp] at subA
  have p6 : P∈F^6 := @inCap W F 48 _ h1 hm hP.mem dp.le
  have a2 : A∈F^2 := @inCap V F 16 _ h1 hc hA.mem hA.degree.le
  have b4 : B∈F^4 := @inCap V F 32 _ h1 hc hB.mem hB.degree.le
  have ga1 : G-A∈F^1 := @inCap W F 8 _ h1 hm (W.sub_mem hG.mem am.mem) subA
  let q := P*G-Cc
  have q7 : q∈F^7 := by
    rw [show q=P*(G-A)+(P-B*A)*A-B*(B-A^2)-(Cc-B^2) by dsimp [q];ring]
    exact (F^7).sub_mem ((F^7).sub_mem ((F^7).add_mem (product_level h1 p6 ga1 (by decide))
      (product_level h1 Z5 a2 (by decide))) (product_level h1 b4 b3 (by decide))) (raised h1 (by decide : 6≤7) c6)
  have notW : q∉W := fun h=>hn ((sub_add_cancel (P*G) Cc) ▸ W.add_mem h (old_mem holdC))
  have qne : q≠0 := fun h=>notW (h ▸ W.zero_mem)
  have qin : q∈augment W (P*G) := (augment W (P*G)).sub_mem (new_mem _ _) (old_mem (old_mem holdC))
  have qsmall := degTopCancel (by decide) (hP.monic.mul hG.monic) hC.normal
    (show (P*G).natDegree=64 by rw [hP.monic.natDegree_mul hG.monic,dp,dG]) hC.degree
  have qd : q.natDegree=56 := by
    have bd : ∀ j∈insert 56 (gatePivots firstMiddle),j<64→j≤56 := by decide
    apply Nat.le_antisymm (bd _ (nw.shape _ qin qne) qsmall)
    by_contra! hh'
    exact notW ((pivot_slice_stable mid nw le_sup_left hh').mp qin)
  have eq : augment W (P*G)=augment W q := augment_eq (show P*G-q∈W by dsimp [q];rw [sub_sub_cancel];exact old_mem holdC)
  exact high_preserve mid nw eq qd q7 h1 hm

theorem first_control {V} (h : GateHistory firstWord V) :
    ∃ (t : ℝ) (H : ℝ[X]), H.Monic ∧ H.natDegree=8 ∧ H∈alignedRows 2 t ∧ Control (levels t H) V := by
  cases h with
  | push mid hf hg df dg hn _ pay =>
    cases mid with
    | push old Hf Hg Df Dg Hn hm Pay =>
      obtain ⟨t,H,mono,hd,ha,hc⟩ := allowed_suffix (s:=[(32,32,64),(16,16,32),(8,8,16)]) old (by decide)
      have one : (1:ℝ[X])∈levels t H := old_mem (low_aligned (by simp))
      have h' := step_control one old Hf Hg Df Dg Hn Pay hm.2.2.2.2.1 hc (by decide)
      exact ⟨t,H,mono,hd,ha,firstLast old one hc Hf Hg Df Dg (.push old Hf Hg Df Dg Hn hm Pay) h' hf hg df dg hn pay⟩

theorem first_dependent {V} (h : GateHistory firstWord V) {p : ℝ[X]} (hp : p∈V) (hd : p.natDegree=56) :
    ¬AlgebraicIndependent ℚ (fun i:Fin 57 => p.coeff i.val) := by
  obtain ⟨t,H,hm,hH,ha,hc⟩ := first_control h
  have hp' := hc p hp
  rw [hd,show weight8 56=7 by decide] at hp'
  exact seventh_level_dependent hm hH ha hp' hd

def allSeventhWords := insert firstWord (insert ninthWord twelveSeventhWords)
theorem fourteen_distinct : allSeventhWords.card=14 := by decide +kernel
theorem fourteen_dependent {l V} (hl : l∈allSeventhWords) (h : GateHistory l V)
    {p : ℝ[X]} (hp : p∈V) (hd : p.natDegree=56) :
    ¬AlgebraicIndependent ℚ (fun i:Fin 57 => p.coeff i.val) := by
  rcases Finset.mem_insert.mp hl with rfl | rest
  · exact first_dependent h hp hd
  rcases Finset.mem_insert.mp rest with rfl | more
  · exact ninth_dependent h hp hd
  exact twelve_seventh_dependent more h hp hd
theorem all_seventh_closure_thin : Thin (wordUnion56 allSeventhWords) :=
  finite_history_family_thin allSeventhWords fun _ hl _ hh _ hp hd => fourteen_dependent hl hh hp hd

def twentyFourWords := tenPlaneWords ∪ allSeventhWords
theorem twenty_four_distinct : twentyFourWords.card=24 := by decide +kernel
theorem joint_word_thin {A B : Finset GateWord} (hA : Thin (wordUnion56 A)) (hB : Thin (wordUnion56 B)) : Thin (wordUnion56 (A∪B)) := by
  have he : wordUnion56 (A ∪ B)=wordUnion56 A∪wordUnion56 B := by
    ext x
    simp only [wordUnion56,Set.mem_ofPred_eq,Finset.mem_union,Set.mem_union]
    grind
  obtain ⟨f,hf,af,e⟩ := hA
  obtain ⟨g,hg,ag,k⟩ := hB
  refine ⟨fun x => f x*g x,hf.mul hg,(af.and ag).mono (fun _ h => mul_ne_zero h.1 h.2),?_⟩
  rw [he,closure_union]
  rintro x (h|h)
  · exact mul_eq_zero.mpr (Or.inl (e _ h))
  exact mul_eq_zero.mpr (Or.inr (k _ h))

theorem twenty_four_closure_thin : Thin (wordUnion56 twentyFourWords) := joint_word_thin ten_plane_closure_thin all_seventh_closure_thin
theorem twenty_four_measure_zero : MeasureTheory.volume (closure (wordUnion56 twentyFourWords))=0 :=
  twenty_four_closure_thin.null
theorem twenty_four_empty_interior : interior (closure (wordUnion56 twentyFourWords))=∅ :=
  twenty_four_closure_thin.empty

#print axioms first_dependent
#print axioms fourteen_distinct
#print axioms all_seventh_closure_thin
#print axioms twenty_four_distinct
#print axioms twenty_four_closure_thin
#print axioms twenty_four_measure_zero
#print axioms twenty_four_empty_interior
end
end MF25.ChapterSix.RealHistory
