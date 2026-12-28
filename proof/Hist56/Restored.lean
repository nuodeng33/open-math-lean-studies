module
public import Hist56.Seventh
public import Hist56.ThreeSquares

@[expose] public section

-- HalfRootHistory.lean
section
/-! EIGHT-FLAGS §4. A fixed quartic linear factor L in the 12-to-16
step absorbs the degree-four part of the square-root correction in row
14. Work before translation in the exact aligned subspaces. -/
namespace MF25.ChapterSix.RealHistory
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps Submodule Module
open scoped Polynomial
noncomputable section
set_option maxRecDepth 4096
private theorem cutDrop {V : Reg} {D e x K m n} (rows : GateRows V D e) (hK : SameRow V m K)
    (hx : x∈V) (hd : x.natDegree≤m) (gap : ∀ j∈D, j<m→j≤n) :
    (x-C (x.coeff m)*K).natDegree≤n := by
  let r := x-C (x.coeff m)*K
  have rm : r∈V := V.sub_mem hx (mul_C_mem _ hK.mem)
  have dr : r.natDegree≤m := (natDegree_sub_le ..).trans (max_le hd ((natDegree_C_mul_le ..).trans hK.degree.le))
  have zr : r.coeff m=0 := by simp only [r,coeff_sub,coeff_C_mul,hK.top,mul_one,sub_self]
  by_cases hz : r=0
  · change r.natDegree≤n; simp [hz]
  have dne : r.natDegree≠m := fun H => leadingCoeff_ne_zero.mpr hz ((coeff_natDegree (p:=r)) ▸ (H.symm ▸ zr))
  exact gap _ (rows.shape _ rm hz) (lt_of_le_of_ne dr dne)

private theorem capMonicAdd {p q : ℝ[X]} {d : ℕ} (hm : p.Monic) (dp : p.natDegree=d) (dq : q.natDegree<d) :
    SameRow ⊤ d (p+q) := by
  have dd : (p+q).natDegree=d := (natDegree_add_eq_left_of_natDegree_lt (dq.trans_le dp.ge)).trans dp
  refine ⟨Submodule.mem_top,?_,dd⟩
  change (p+q).leadingCoeff=1
  rw [←coeff_natDegree,dd,coeff_add,coeff_eq_zero_of_natDegree_lt dq,add_zero]
  exact dp ▸ hm.coeff_natDegree

private theorem residual27 {t : ℝ} {Q R : ℝ[X]} (q : SameRow ⊤ 28 Q)
    (qa : Q∈alignedRows 7 t) (ra : R∈alignedRows 7 t) :
    (R-C (R.coeff 28)*Q).natDegree≤26 := by
  let E := R-C (R.coeff 28)*Q
  have re : E∈alignedRows 7 t := (alignedRows 7 t).sub_mem ra (mul_C_mem _ qa)
  have z28 : E.coeff 28=0 := by simp only [E,coeff_sub,coeff_C_mul,q.top,mul_one,sub_self]
  have z27 : E.coeff 27=0 := by rw [(aligned_iff.mp re).2];simp [z28]
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rcases (show 28<j ∨ j=27 ∨ j=28 by omega) with k|rfl|rfl
  · exact coeff_eq_zero_of_natDegree_lt ((aligned_iff.mp re).1.trans_lt k)
  · exact z27
  exact z28

private theorem squareRepair {W : Reg} {D e t} (rows : GateRows W D e)
    {P T L B F G R : ℝ[X]} (p4 : P∈alignedRows 4 t) (l1 : L∈alignedRows 1 t) (pe : P=T*L)
    (hP : SameRow W 16 P) (hB : SameRow W 32 B) (Fh : SameRow W 28 F) (Gh : SameRow W 28 G)
    (b7 : B-P^2∈alignedRows 7 t) (h28 : ∀ X, SameRow W 28 X → X-P*T∈alignedRows 6 t)
    (grid : ∀ k,0<k→∀ x∈W,x.natDegree≤4*k→x∈alignedRows k t)
    (cut32 : ∀ j∈D,j<32→j≤28) (cut28 : ∀ j∈D,j<28→j≤16)
    (cut16 : ∀ j∈D,j<16→j≤12) (hR : R∈W) (dR : R.natDegree≤32) :
    ∃ Q : ℝ[X], Q.Monic ∧ Q.natDegree=28 ∧ (F*G+R-Q^2).natDegree≤26 := by
  have twoI : (2:ℝ[X])*C (2:ℝ)⁻¹ = 1 := by change C (2:ℝ)*C _=1;rw [←map_mul];norm_num
  have twice (x : ℝ) : (2:ℝ[X])*C (x/2)=C x := by change C (2:ℝ)*C _=C _;rw [←map_mul];congr 1;ring
  let M := C (2:ℝ)⁻¹*(F+G)
  let N := C (2:ℝ)⁻¹*(F-G)
  have mw : M∈W := mul_C_mem _ (W.add_mem Fh.mem Gh.mem)
  have nw : N∈W := mul_C_mem _ (W.sub_mem Fh.mem Gh.mem)
  have mdeg : M.natDegree≤28 := (natDegree_C_mul_le ..).trans ((natDegree_add_le ..).trans (max_le Fh.degree.le Gh.degree.le))
  have mt : M.coeff 28=1 := by simp [M,coeff_C_mul,Fh.top,Gh.top];norm_num
  have mm : M.Monic := monic_of_natDegree_le_of_coeff_eq_one 28 mdeg mt
  have dM : M.natDegree=28 := le_antisymm mdeg (le_natDegree_of_ne_zero (mt ▸ one_ne_zero))
  have M28 : SameRow W 28 M := ⟨mw,mm,dM⟩
  have n16 : N.natDegree≤16 := by
    apply (natDegree_C_mul_le ..).trans
    have hdiff := cutDrop rows Gh Fh.mem Fh.degree.le cut28
    simpa [Fh.top] using hdiff
  let a := R.coeff 32
  let U := R-C a*B
  have uw : U∈W := W.sub_mem hR (mul_C_mem _ hB.mem)
  have dU : U.natDegree≤28 := cutDrop rows hB hR dR cut32
  let d := U.coeff 28
  let V := U-C d*M
  have vw : V∈W := W.sub_mem uw (mul_C_mem _ mw)
  have dV : V.natDegree≤16 := cutDrop rows M28 uw dU cut28
  let b := N.coeff 16
  let E := N-C b*P
  have ew : E∈W := W.sub_mem nw (mul_C_mem _ hP.mem)
  have dE : E.natDegree≤12 := cutDrop rows hP nw n16 cut16
  let k := a-b^2
  let S := C (d/2)+C (k/2)*L
  let Q₀ := M+S
  have s1 : S∈alignedRows 1 t := (alignedRows 1 t).add_mem (low_aligned_const _ _) (mul_C_mem _ l1)
  have Q₀m := capMonicAdd mm dM ((aligned_iff.mp s1).1.trans_lt (by decide))
  have q7 : Q₀∈alignedRows 7 t := (alignedRows 7 t).add_mem (grid _ (by decide) _ mw mdeg) (aligned_mono (by decide : 1<7) s1)
  have E3 := grid 3 (by decide) E ew dE
  have v7 := aligned_mono (by decide : 4<7) (grid 4 (by decide) V vw dV)
  have n7 : N^2-C (b^2)*P^2∈alignedRows 7 t := by
    rw [show N^2-C (b^2)*P^2=(N+C b*P)*E by dsimp [E]; rw [map_pow];ring]
    exact aligned_mul (i:=4) (j:=3) (by decide) (by decide) ((alignedRows 4 t).add_mem (grid 4 (by decide) _ nw n16) (mul_C_mem _ p4)) E3
  have l7 : P^2-M*L∈alignedRows 7 t := by
    rw [show P^2-M*L= -(M-P*T)*L by rw [pe];ring]
    exact aligned_mul (i:=6) (j:=1) (by decide) (by decide) ((alignedRows 6 t).neg_mem (h28 _ M28)) l1
  have s7 := aligned_mono (by decide : 2<7) (aligned_mul (i:=1) (j:=1) (by decide) (by decide) s1 s1)
  let H := F*G+R-Q₀^2
  have id : H=V+C a*(B-P^2)-(N^2-C (b^2)*P^2)+C k*(P^2-M*L)-S*S := by
    have eF : M+N=F := by calc
      _ = (2*C (2:ℝ)⁻¹)*F := by dsimp [M,N];ring
      _ = F := by rw [twoI,one_mul]
    have eG : M-N=G := by calc
      _ = (2*C (2:ℝ)⁻¹)*G := by dsimp [M,N];ring
      _ = G := by rw [twoI,one_mul]
    have eS : 2*S=C d+C k*L := by dsimp only [S];rw [mul_add,←mul_assoc,twice,twice]
    have eK : C k=C a-C (b^2) := map_sub .. 
    change F*G+R-(M+S)^2=_
    rw [←eF,←eG,show (M+N)*(M-N)=M^2-N^2 by ring,show (M+S)^2=M^2+M*(2*S)+S*S by ring,eS,eK]
    dsimp only [U,V]
    ring
  have h7 : H∈alignedRows 7 t := id ▸ (alignedRows 7 t).sub_mem ((alignedRows 7 t).add_mem
    ((alignedRows 7 t).sub_mem ((alignedRows 7 t).add_mem v7 (mul_C_mem _ b7)) n7) (mul_C_mem _ l7)) s7
  let c := H.coeff 28
  let Q := Q₀+C (c/2)
  have Qm := capMonicAdd Q₀m.normal Q₀m.degree (show (C (c/2)).natDegree<28 by simp)
  refine ⟨Q,Qm.normal,Qm.degree,?_⟩
  rw [show F*G+R-Q^2=(H-C c*Q₀)-C ((c/2)^2) by dsimp only [Q,H];rw [map_pow,show (Q₀+C (c/2))^2=Q₀^2+Q₀*(2*C (c/2))+C (c/2)^2 by ring,twice];ring]
  exact (natDegree_sub_le ..).trans (max_le (residual27 Q₀m q7 h7) (by simp))

/-- Translation-covariant single missing row of every possible polynomial
below each cut. In particular this is about whole real register subspaces. -/
def Grid (t : ℝ) (V : Reg) := ∀ k, 0<k → ∀ x∈V, x.natDegree≤4*k → x∈alignedRows k t
private theorem aligned_raise {t : ℝ} {i j : ℕ} (h : i≤j) : alignedRows i t≤alignedRows j t := by
  rcases h.eq_or_lt with rfl|hh
  · exact le_rfl
  exact aligned_mono hh
private theorem gridOrdinary {l V f g a b} {t : ℝ} {i j : ℕ}
    (prev : GateHistory l V) (newH : GateHistory ((a,b,a+b)::l) (augment V (f*g))) (grid : Grid t V)
    (hi : 0 < i) (hj : 0 < j) (da : a=4*i) (db : b=4*j)
    (hf : GateInput V f) (hg : GateInput V g) (df : f.natDegree=a) (dg : g.natDegree=b) :
    Grid t (augment V (f*g)) := by
  obtain ⟨e,_,old,_,_⟩ := prev.funded
  obtain ⟨u,_,nw,_,_⟩ := newH.funded
  have dm : (f*g).natDegree=a+b := by rw [hf.monic.natDegree_mul hg.monic,df,dg]
  have hm := aligned_mul hi hj (grid _ hi _ hf.mem (df.trans da).le) (grid _ hj _ hg.mem (dg.trans db).le)
  intro k hk p hp hd
  by_cases h : k < i+j
  · have below : p.natDegree<a+b := by omega
    exact grid _ hk _ ((pivot_slice_stable old nw le_sup_left below).mp hp) hd
  have hu : i+j≤k := by omega
  obtain ⟨P,hP,c,eq⟩ := mem_augment.mp hp
  rw [smul_eq_C_mul] at eq
  have dP : P.natDegree≤4*k := by
    rw [show P=p-C c*(f*g) by rw [←eq,add_sub_cancel_right]]
    exact (natDegree_sub_le ..).trans (max_le hd ((natDegree_C_mul_le ..).trans (by omega)))
  exact eq ▸ (alignedRows k t).add_mem (grid _ hk _ hP dP) (mul_C_mem _ (aligned_raise hu hm))

def gridAdmissible : GateWord→Prop
  | [] => True
  | (a,b,z)::r => gridAdmissible r ∧ 0<a/4 ∧ 0<b/4 ∧ a=4*(a/4) ∧ b=4*(b/4) ∧ z=a+b
instance (s : GateWord) : Decidable (gridAdmissible s) := by
  induction s with
  | nil => exact isTrue trivial
  | cons v s ih =>
    obtain ⟨a,b,z⟩ := v
    unfold gridAdmissible
    let _ := ih
    infer_instance
private theorem prefixGrid {s V} (h : GateHistory (s++e4s) V) (ok : gridAdmissible s) :
    ∃t, Grid t V := by
  induction s generalizing V with
  | nil =>
    obtain ⟨e,_,rows,_,_⟩ := h.funded
    refine ⟨quarticSlope e,?_⟩
    intro k hk p hp hd
    have cap := h.cap (by decide : ∀ j∈gatePivots e4s,j≤4) p hp
    by_cases h1 : k=1
    · subst k;exact rows.align4 (by decide) (by decide) hp cap
    exact low_aligned (by omega)
  | cons v s ih =>
    obtain ⟨a,b,z⟩ := v
    obtain ⟨o,ia,ib,da,db,rfl⟩ := ok
    cases h with
    | push prev hf hg df dg hn mm pay =>
      obtain ⟨t,H⟩ := ih prev o
      exact ⟨t,gridOrdinary prev (.push prev hf hg df dg hn mm pay) H ia ib da db hf hg df dg⟩

def halfBase : GateWord := [(16,16,32),(12,4,16),(8,4,12),(4,4,8)]++e4s
def halfMiddle : GateWord := (16,16,28)::halfBase
def halfWord : GateWord := (28,28,56)::halfMiddle



private theorem half28 {V : Reg} {t : ℝ} (hh : GateHistory halfBase V) (gr : Grid t V)
    {T P f g u v X : ℝ[X]} (hT : SameRow V 12 T) (hP : SameRow V 16 P)
    (fr : SameRow V 16 f) (gr' : SameRow V 16 g) (ur : SameRow V 16 u) (vr : SameRow V 16 v)
    (uv : u*v∈V) (Xr : SameRow (augment V (f*g)) 28 X) : X-P*T∈alignedRows 6 t := by
  obtain ⟨e,_,rows,_,_⟩ := hh.funded
  let S := (f-u)+(g-v)
  let J := (f-P)*(g-P)-(u-P)*(v-P)
  let q := f*g-u*v
  have eq : q=P*S+J := by dsimp [q,S,J];ring
  have ew : augment V (f*g)=augment V q := augment_eq (show f*g-q∈V by dsimp [q];rw [sub_sub_cancel];exact uv)
  have prv : previous (gatePivots halfBase) 16=12 := by decide
  have sd {x y} (hx : SameRow V 16 x) (hy : SameRow V 16 y) : (x-y).natDegree≤12 :=
    prv ▸ hx.difference hy rows
  have sp {x y} (hx : SameRow V 16 x) (hy : SameRow V 16 y) : x-y∈alignedRows 3 t :=
    gr _ (by decide) _ (V.sub_mem hx.mem hy.mem) (sd hx hy)
  have sV : S∈V := V.add_mem (V.sub_mem fr.mem ur.mem) (V.sub_mem gr'.mem vr.mem)
  have sD : S.natDegree≤12 := (natDegree_add_le ..).trans (max_le (sd fr ur) (sd gr' vr))
  have j6 : J∈alignedRows 6 t := (alignedRows 6 t).sub_mem
    (aligned_mul (i:=3) (j:=3) (by decide) (by decide) (sp fr hP) (sp gr' hP))
    (aligned_mul (i:=3) (j:=3) (by decide) (by decide) (sp ur hP) (sp vr hP))
  have dQ : q.natDegree≤28 := by
    rw [eq];exact (natDegree_add_le ..).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add hP.degree.le sD))
      ((aligned_iff.mp j6).1.trans (by decide)))
  obtain ⟨Z,hZ,c,hx⟩ := mem_augment.mp (ew ▸ Xr.mem)
  rw [smul_eq_C_mul] at hx
  have zD : Z.natDegree≤28 := by
    rw [show Z=X-C c*q by rw [←hx,add_sub_cancel_right]]
    exact (natDegree_sub_le ..).trans (max_le Xr.degree.le ((natDegree_C_mul_le ..).trans dQ))
  have z16 : Z.natDegree≤16 := by
    by_cases hz : Z=0
    · simp [hz]
    exact (show ∀ i∈gatePivots halfBase,i≤28→i≤16 by decide) _ (rows.shape _ hZ hz) zD
  let b := S.coeff 12
  let A := S-C b*T
  have dA : A.natDegree≤8 := cutDrop rows hT sV sD (by decide)
  have a2 := gr 2 (by decide) A (V.sub_mem sV (mul_C_mem _ hT.mem)) dA
  have u6 : (X-C (c*b)*(P*T))∈alignedRows 6 t := by
    rw [show X-C (c*b)*(P*T)=Z+C c*(P*A+J) by rw [←hx,eq,map_mul];dsimp [A];ring]
    exact (alignedRows 6 t).add_mem (aligned_mono (by decide : 4<6) (gr 4 (by decide) Z hZ z16))
      (mul_C_mem _ ((alignedRows 6 t).add_mem (aligned_mul (i:=4) (j:=2) (by decide) (by decide) (gr _ (by decide) _ hP.mem hP.degree.le) a2) j6))
  have pp : (P*T).natDegree=28 := by rw [hP.normal.natDegree_mul hT.normal,hP.degree,hT.degree]
  have top : (P*T).coeff 28=1 := pp ▸ (hP.normal.mul hT.normal).coeff_natDegree
  have z := coeff_eq_zero_of_natDegree_lt ((aligned_iff.mp u6).1.trans_lt (by decide : 4*6<28))
  rw [coeff_sub,coeff_C_mul,Xr.top,top,mul_one] at z
  simpa only [show c*b=1 by linarith only [z],map_one,one_mul] using u6

private theorem grid28 {V : Reg} {t : ℝ} (base : GateHistory halfBase V)
    {x y P T : ℝ[X]} (mid : GateHistory halfMiddle (augment V (x*y))) (gr : Grid t V)
    (hx : SameRow V 16 x) (hy : SameRow V 16 y)
    (p4 : P∈alignedRows 4 t) (t3 : T∈alignedRows 3 t)
    (half : ∀ X, SameRow (augment V (x*y)) 28 X→ X-P*T∈alignedRows 6 t) :
    Grid t (augment V (x*y)) := by
  obtain ⟨e,_,old,_,_⟩ := base.funded
  obtain ⟨u,_,nw,_,_⟩ := mid.funded
  have x7 := half (u 28) (nw.column (by decide))
  have ur : u 28∈alignedRows 7 t := by
    rw [←sub_add_cancel (u 28) (P*T)]
    exact (alignedRows 7 t).add_mem (aligned_mono (by decide : 6<7) x7) (aligned_mul (i:=4) (j:=3) (by decide) (by decide) p4 t3)
  intro k hk z hz zd
  by_cases hk7 : k<7
  · exact gr _ hk _ ((pivot_slice_stable old nw le_sup_left (by omega : z.natDegree<28)).mp hz) zd
  by_cases k7 : k=7
  · subst k
    have top := nw.column (by decide : 28∈gatePivots halfMiddle)
    have dsmall := cutDrop nw top hz zd (show ∀j∈gatePivots halfMiddle,j<28→j≤16 by decide)
    have low : (z-C (z.coeff 28)*(u 28))∈alignedRows 7 t := low_aligned (dsmall.trans_lt (by decide))
    rw [←sub_add_cancel z (C (z.coeff 28)*(u 28))]
    exact (alignedRows 7 t).add_mem low (mul_C_mem _ ur)
  have hi : 8≤k := by omega
  apply aligned_raise hi
  apply (augment_le (W:=alignedRows 8 t) _ _) hz
  · intro b hb
    exact gr 8 (by decide) _ hb (base.cap (by decide) _ hb)
  · exact aligned_mul (i:=4) (j:=4) (by decide) (by decide) (gr _ (by decide) _ hx.mem hx.degree.le) (gr _ (by decide) _ hy.mem hy.degree.le)

private theorem halfProducts {V} (h : GateHistory halfBase V) :
    ∃ T L u v : ℝ[X], SameRow V 12 T ∧ SameRow V 4 L ∧ SameRow V 16 (T*L) ∧
    SameRow V 16 u ∧ SameRow V 16 v ∧ SameRow V 32 (u*v) := by
  cases h with
  | @push _ Z u v _ _ _ prev hu hv du dv _ _ _ =>
    cases prev with
    | @push _ E T L _ _ _ _ hT hL dT dL _ _ _ =>
      exact ⟨T,L,u,v,⟨old_mem (old_mem hT.mem),hT.monic,dT⟩,⟨old_mem (old_mem hL.mem),hL.monic,dL⟩,
        ⟨old_mem (new_mem _ _),hT.monic.mul hL.monic,by rw [hT.monic.natDegree_mul hL.monic,dT,dL]⟩,
        ⟨old_mem hu.mem,hu.monic,du⟩,⟨old_mem hv.mem,hv.monic,dv⟩,
        ⟨new_mem _ _,hu.monic.mul hv.monic,by rw [hu.monic.natDegree_mul hv.monic,du,dv]⟩⟩

/-- For a literal row-14 eight-multiplication realization, without any normalization
of the given coefficients, the high part is a scaled square down through row 27. -/
theorem half_approximation {W : Reg} (h : GateHistory halfWord W) {Y : ℝ[X]} (hY : Y∈W) (dY : Y.natDegree=56) :
    ∃ (c : ℝ) (Q R : ℝ[X]), Q.Monic ∧ Q.natDegree=28 ∧ R.natDegree≤26 ∧ Y=C c*(Q^2+R) := by
  cases h with
  | @push _ W F G _ _ _ mid f28 g28 dF dG _ _ _ =>
    obtain ⟨R,hr,c,heq⟩ := mem_augment.mp hY
    rw [smul_eq_C_mul] at heq
    have dR := mid.cap (by decide : ∀ j∈gatePivots halfMiddle,j≤32) R hr
    have cn : c≠0 := by
      rintro rfl
      simp at heq
      rw [heq] at dR
      omega
    cases mid with
    | @push _ V f g _ _ _ base hf hg df dg hn move pay =>
      let hmid : GateHistory halfMiddle (augment V (f*g)) := .push base hf hg df dg hn move pay
      obtain ⟨t,gr⟩ := prefixGrid (s:=[(16,16,32),(12,4,16),(8,4,12),(4,4,8)]) base (by decide)
      obtain ⟨T,L,u,v,hT,hL,hP,hu,hv,hB⟩ := halfProducts base
      let P := T*L
      let B := u*v
      have hm : ∀ X, SameRow (augment V (f*g)) 28 X→ X-P*T∈alignedRows 6 t :=
        fun _ X => half28 base gr hT hP ⟨hf.mem,hf.monic,df⟩ ⟨hg.mem,hg.monic,dg⟩ hu hv hB.mem X
      have p4 := gr 4 (by decide) _ hP.mem hP.degree.le
      have t3 := gr 3 (by decide) _ hT.mem hT.degree.le
      have l1 := gr 1 (by decide) _ hL.mem hL.degree.le
      have grid := grid28 base hmid gr ⟨hf.mem,hf.monic,df⟩ ⟨hg.mem,hg.monic,dg⟩ p4 t3 hm
      obtain ⟨i,_,old,_,_⟩ := base.funded
      obtain ⟨e,_,rows,_,_⟩ := pay
      have buf {s} (hs : SameRow V 16 s) : s-P∈alignedRows 3 t :=
        gr _ (by decide) _ (V.sub_mem hs.mem hP.mem) ((hs.difference hP old).trans (by decide))
      have b7 : B-P^2∈alignedRows 7 t := by
        rw [show B-P^2= v*(u-P)+P*(v-P) by dsimp [B];ring]
        exact (alignedRows 7 t).add_mem (aligned_mul (i:=4) (j:=3) (by decide) (by decide) (gr 4 (by decide) _ hv.mem hv.degree.le) (buf hu))
          (aligned_mul (i:=4) (j:=3) (by decide) (by decide) p4 (buf hv))
      have cR := mul_C_mem c⁻¹ hr
      have cD : (C c⁻¹*R).natDegree≤32 := (natDegree_C_mul_le ..).trans dR
      obtain ⟨Q,mq,dq,rem⟩ := squareRepair rows p4 l1 rfl ⟨old_mem hP.mem,hP.normal,hP.degree⟩
        ⟨old_mem hB.mem,hB.normal,hB.degree⟩ ⟨f28.mem,f28.monic,dF⟩ ⟨g28.mem,g28.monic,dG⟩ b7 hm grid
        (by decide) (by decide) (by decide) cR cD
      refine ⟨c,Q,_,mq,dq,rem,?_⟩
      rw [add_sub_cancel,←heq,mul_add,←mul_assoc (C c) (C c⁻¹) R,←map_mul,mul_inv_cancel₀ cn,map_one,one_mul,add_comm]

theorem square_approx_dependent {Y Q R : ℝ[X]} {c : ℝ} (hd : Q.natDegree=28)
    (hm : Q.Monic) (hr : R.natDegree≤26) (hy : Y=C c*(Q^2+R)) :
    ¬AlgebraicIndependent ℚ (fun i : Fin 57 => Y.coeff i.val) := by
  let u := recordRows {c} (Finset.range 28) Q
  let v := recordRows u (Finset.range 27) R
  have hs : ({c}:Finset ℝ) ⊆ u := incl_record ..
  have hv : u⊆v := incl_record ..
  have hQ : Known u Q := by
    intro j
    rcases lt_trichotomy j 28 with hj|rfl|hj
    · exact record_known _ _ (Finset.mem_range.mpr hj)
    · rw [←hd,hm.coeff_natDegree]; exact (scalars _).one_mem
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj)];exact (scalars _).zero_mem
  have hR : Known v R := by
    intro j
    by_cases hj : j<27
    · exact record_known _ _ (Finset.mem_range.mpr hj)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree<j)];exact (scalars _).zero_mem
  have hC : c∈scalars v := scalar_recorded ((hs.trans hv) (Finset.mem_singleton_self _))
  have hpow (k : ℕ) : Known v (Q^k) := by
    induction k with
    | zero => rw [pow_zero]; simpa using (known_X_pow v 0)
    | succ n ih => rw [pow_succ]; exact ih.mul (hQ.mono hv)
  have hY : Known v Y := hy ▸ ((hpow 2).add hR).scale hC
  have cu := record_size {c} (Finset.range 28) Q
  have cv := record_size u (Finset.range 27) R
  change u.card ≤ _ at cu
  change v.card ≤ _ at cv
  simp only [Finset.card_singleton,Finset.card_range] at cu cv
  intro h
  have H := independent_cost h hY
  omega


theorem half_dependent {V} (h : GateHistory halfWord V) {Y : ℝ[X]} (hy : Y∈V) (d : Y.natDegree=56) :
    ¬AlgebraicIndependent ℚ (fun i:Fin 57=> Y.coeff i.val) := by
  obtain ⟨_,_,_,hm,hd,hr,e⟩ := half_approximation h hy d
  exact square_approx_dependent hd hm hr e

def allExcludedWords := ({halfWord}:Finset GateWord) ∪ twentyFourWords
theorem all_excluded_card : allExcludedWords.card=25 := by decide +kernel
theorem all_excluded_closure_thin : Thin (wordUnion56 allExcludedWords) := by
  apply joint_word_thin _ twenty_four_closure_thin
  apply finite_history_family_thin
  intro l hl V hh p hp hd
  rcases Finset.mem_singleton.mp hl with rfl
  exact half_dependent hh hp hd
theorem all_excluded_measure_zero : MeasureTheory.volume (closure (wordUnion56 allExcludedWords))=0 :=
  all_excluded_closure_thin.null
theorem all_excluded_empty_interior : interior (closure (wordUnion56 allExcludedWords))=∅ :=
  all_excluded_closure_thin.empty

#print axioms half_approximation
#print axioms half_dependent
#print axioms all_excluded_card
#print axioms all_excluded_closure_thin
#print axioms all_excluded_measure_zero
#print axioms all_excluded_empty_interior
end
end MF25.ChapterSix.RealHistory
end

-- RestoredHistories56.lean
section
/-! EIGHT-FLAGS §1: the literal 58 histories produced by the published
unmerging code, before the SYNTHESIS §1 early residue test. Models the
finite list exactly, not an axiom that the list covers all eight-gate programs. -/
namespace MF25.ChapterSix.RealHistory
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps Submodule Module
open scoped Polynomial
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def originalRootTail : GateWord := [(48,8,56),(24,24,40),(24,24,48),(16,8,24),(8,8,16)]
def originalRootWord : GateWord := originalRootTail++e8s
def restored58 : Finset GateWord := {
  [(48,16,56),(32,32,48),(32,32,64),(16,16,32),(8,8,16),(4,4,8)]++e4s,
  [(32,32,56),(32,32,64),(24,8,32),(16,8,24),(8,8,16),(4,4,8)]++e4s,
  [(32,32,56),(32,32,64),(16,16,32),(16,8,24),(8,8,16),(4,4,8)]++e4s,
  [(32,32,56),(32,32,64),(16,16,24),(16,16,32),(8,8,16),(4,4,8)]++e4s,
  [(32,32,56),(32,32,64),(16,8,24),(16,16,32),(8,8,16),(4,4,8)]++e4s,
  [(32,32,56),(16,16,24),(32,32,64),(16,16,32),(8,8,16),(4,4,8)]++e4s,
  [(32,24,56),(32,16,48),(16,16,24),(16,16,32),(8,8,16),(4,4,8)]++e4s,
  [(32,24,56),(24,24,48),(16,16,24),(16,16,32),(8,8,16),(4,4,8)]++e4s,
  [(32,24,56),(24,24,32),(24,24,48),(16,8,24),(8,8,16),(4,4,8)]++e4s,
  [(32,24,56),(16,16,23),(16,16,24),(16,16,32),(8,8,16),(4,4,8)]++e4s,
  [(32,24,56),(16,16,22),(16,16,24),(16,16,32),(8,8,16),(4,4,8)]++e4s,
  [(32,24,56),(16,16,21),(16,16,24),(16,16,32),(8,8,16),(4,4,8)]++e4s,
  [(32,24,56),(16,16,20),(16,16,24),(16,16,32),(8,8,16),(4,4,8)]++e4s,
  [(28,28,56),(16,16,28),(16,16,32),(12,4,16),(8,4,12),(4,4,8)]++e4s,
  [(28,28,56),(16,16,28),(16,16,32),(8,8,12),(8,8,16),(4,4,8)]++e4s,
  [(28,28,56),(16,16,28),(16,16,32),(8,4,12),(8,8,16),(4,4,8)]++e4s,
  [(32,24,56),(16,16,32),(12,12,16),(12,12,24),(8,4,12),(4,4,8)]++e4s,
  [(32,24,56),(16,16,24),(16,16,32),(12,4,16),(8,4,12),(4,4,8)]++e4s,
  [(32,24,56),(16,16,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8)]++e4s,
  [(32,24,56),(16,16,24),(16,16,32),(8,4,12),(8,8,16),(4,4,8)]++e4s,
  [(48,8,56),(24,24,40),(24,24,48),(16,8,24),(8,8,16),(4,4,8)]++e4s,
  [(40,16,56),(24,24,40),(24,24,48),(16,8,24),(8,8,16),(4,4,8)]++e4s,
  [(28,28,56),(24,24,28),(24,24,48),(16,8,24),(8,8,16),(4,4,8)]++e4s,
  [(40,16,56),(24,16,40),(12,12,16),(12,12,24),(8,4,12),(4,4,8)]++e4s,
  [(28,28,56),(16,12,28),(12,12,16),(12,12,24),(8,4,12),(4,4,8)]++e4s,
  [(28,28,56),(16,12,24),(16,12,28),(12,4,16),(8,4,12),(4,4,8)]++e4s,
  [(28,28,56),(16,12,24),(16,12,28),(8,8,12),(8,8,16),(4,4,8)]++e4s,
  [(28,28,56),(16,12,24),(16,12,28),(8,4,12),(8,8,16),(4,4,8)]++e4s,
  [(40,16,56),(20,20,36),(20,20,40),(16,4,20),(8,8,16),(4,4,8)]++e4s,
  [(36,20,56),(20,20,36),(20,20,40),(16,4,20),(8,8,16),(4,4,8)]++e4s,
  [(40,16,56),(20,20,40),(12,8,16),(12,8,20),(8,4,12),(4,4,8)]++e4s,
  [(36,20,56),(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8)]++e4s,
  [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6)]++e4s,
  [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,6),(4,4,8)]++e4s,
  [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,2,6),(4,4,8)]++e4s,
  [(48,8,56),(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8)]++e4s,
  [(32,24,56),(24,24,32),(24,24,48),(12,12,24),(8,4,12),(4,4,8)]++e4s,
  [(28,28,56),(24,24,28),(24,24,48),(12,12,24),(8,4,12),(4,4,8)]++e4s,
  [(48,8,56),(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8)]++e4s,
  [(44,12,56),(24,20,44),(12,12,20),(12,12,24),(8,4,12),(4,4,8)]++e4s,
  [(36,20,56),(24,12,36),(12,12,20),(12,12,24),(8,4,12),(4,4,8)]++e4s,
  [(32,24,56),(24,8,32),(12,12,20),(12,12,24),(8,4,12),(4,4,8)]++e4s,
  [(32,24,56),(20,12,32),(12,12,20),(12,12,24),(8,4,12),(4,4,8)]++e4s,
  [(28,28,56),(24,4,28),(12,12,20),(12,12,24),(8,4,12),(4,4,8)]++e4s,
  [(28,28,56),(20,8,28),(12,12,20),(12,12,24),(8,4,12),(4,4,8)]++e4s,
  [(28,28,56),(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8)]++e4s,
  [(28,28,56),(20,20,28),(20,20,40),(12,8,20),(8,4,12),(4,4,8)]++e4s,
  [(28,28,56),(14,14,26),(14,14,28),(12,2,14),(8,4,12),(4,4,8)]++e4s,
  [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(8,2,10),(4,4,8)]++e4s,
  [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6)]++e4s,
  [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(4,4,6),(4,4,8)]++e4s,
  [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(4,2,6),(4,4,8)]++e4s,
  [(40,16,56),(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6)]++e4s,
  [(36,20,56),(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6)]++e4s,
  [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6)]++e4s,
  [(28,28,56),(14,14,21),(14,14,28),(7,7,14),(6,1,7),(4,2,6)]++e4s,
  [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(5,5,10),(4,1,5)]++e4s,
  [(28,28,56),(14,14,23),(14,14,28),(9,5,14),(5,4,9),(4,1,5)]++e4s}
def listed32 : Finset GateWord := {
  [(32,24,56),(16,16,32),(12,12,16),(12,12,24),(8,4,12),(4,4,8)]++e4s /- row 17 -/,
  [(32,24,56),(16,16,24),(16,16,32),(12,4,16),(8,4,12),(4,4,8)]++e4s /- row 18 -/,
  [(28,28,56),(24,24,28),(24,24,48),(16,8,24),(8,8,16),(4,4,8)]++e4s /- row 22 -/,
  [(40,16,56),(24,16,40),(12,12,16),(12,12,24),(8,4,12),(4,4,8)]++e4s /- row 23 -/,
  [(28,28,56),(16,12,28),(12,12,16),(12,12,24),(8,4,12),(4,4,8)]++e4s /- row 24 -/,
  [(28,28,56),(16,12,24),(16,12,28),(12,4,16),(8,4,12),(4,4,8)]++e4s /- row 25 -/,
  [(40,16,56),(20,20,36),(20,20,40),(16,4,20),(8,8,16),(4,4,8)]++e4s /- row 28 -/,
  [(36,20,56),(20,20,36),(20,20,40),(16,4,20),(8,8,16),(4,4,8)]++e4s /- row 29 -/,
  [(40,16,56),(20,20,40),(12,8,16),(12,8,20),(8,4,12),(4,4,8)]++e4s /- row 30 -/,
  [(36,20,56),(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8)]++e4s /- row 31 -/,
  [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6)]++e4s /- row 32 -/,
  [(48,8,56),(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8)]++e4s /- row 35 -/,
  [(32,24,56),(24,24,32),(24,24,48),(12,12,24),(8,4,12),(4,4,8)]++e4s /- row 36 -/,
  [(28,28,56),(24,24,28),(24,24,48),(12,12,24),(8,4,12),(4,4,8)]++e4s /- row 37 -/,
  [(48,8,56),(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8)]++e4s /- row 38 -/,
  [(44,12,56),(24,20,44),(12,12,20),(12,12,24),(8,4,12),(4,4,8)]++e4s /- row 39 -/,
  [(36,20,56),(24,12,36),(12,12,20),(12,12,24),(8,4,12),(4,4,8)]++e4s /- row 40 -/,
  [(32,24,56),(24,8,32),(12,12,20),(12,12,24),(8,4,12),(4,4,8)]++e4s /- row 41 -/,
  [(32,24,56),(20,12,32),(12,12,20),(12,12,24),(8,4,12),(4,4,8)]++e4s /- row 42 -/,
  [(28,28,56),(24,4,28),(12,12,20),(12,12,24),(8,4,12),(4,4,8)]++e4s /- row 43 -/,
  [(28,28,56),(20,8,28),(12,12,20),(12,12,24),(8,4,12),(4,4,8)]++e4s /- row 44 -/,
  [(28,28,56),(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8)]++e4s /- row 45 -/,
  [(28,28,56),(20,20,28),(20,20,40),(12,8,20),(8,4,12),(4,4,8)]++e4s /- row 46 -/,
  [(28,28,56),(14,14,26),(14,14,28),(12,2,14),(8,4,12),(4,4,8)]++e4s /- row 47 -/,
  [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(8,2,10),(4,4,8)]++e4s /- row 48 -/,
  [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6)]++e4s /- row 49 -/,
  [(40,16,56),(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6)]++e4s /- row 52 -/,
  [(36,20,56),(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6)]++e4s /- row 53 -/,
  [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6)]++e4s /- row 54 -/,
  [(28,28,56),(14,14,21),(14,14,28),(7,7,14),(6,1,7),(4,2,6)]++e4s /- row 55 -/,
  [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(5,5,10),(4,1,5)]++e4s /- row 56 -/,
  [(28,28,56),(14,14,23),(14,14,28),(9,5,14),(5,4,9),(4,1,5)]++e4s /- row 57 -/}
def all26 := ({originalRootWord}: Finset GateWord) ∪ allExcludedWords
theorem exact_partition : restored58 = listed32 ∪ all26 := by decide +kernel
theorem source_counts : restored58.card=58 ∧ listed32.card=32 ∧ all26.card=26 ∧ Disjoint listed32 all26 := by decide +kernel

theorem early_root_dependent {V} (h : GateHistory originalRootWord V) {p : ℝ[X]} (hp : p∈V) (hd : p.natDegree=56) :
    ¬AlgebraicIndependent ℚ (fun i:Fin 57 => p.coeff i.val) := by
  obtain ⟨t,H,hm,hH,ha,hc⟩ := allowed_suffix (s:=originalRootTail) h (by decide +kernel)
  have k := hc _ hp
  rw [hd,show weight8 56=7 by decide] at k
  exact seventh_level_dependent hm hH ha k hd
theorem original_exclusions_thin : Thin (wordUnion56 all26) := by
  apply joint_word_thin _ all_excluded_closure_thin
  apply finite_history_family_thin
  intro l hl V hh p hp hd
  rcases Finset.mem_singleton.mp hl with rfl
  exact early_root_dependent hh hp hd

/-- All targets in the exact restored table but not in the 32 remaining
histories lie in one proper real algebraic subset, including their closure. -/
theorem restored_minus_32_thin : Thin ((wordUnion56 restored58) \ (wordUnion56 listed32)) := by
  obtain ⟨f,hf,good,sub⟩ := original_exclusions_thin
  refine ⟨f,hf,good,fun x hx => sub x (closure_mono ?_ hx)⟩
  rintro y ⟨⟨l,hl,hist⟩,notL⟩
  have e := Finset.mem_union.mp (exact_partition ▸ hl)
  rcases e with q|q
  · exact False.elim (notL ⟨l,q,hist⟩)
  exact ⟨l,q,hist⟩
theorem restored_minus_32_null : MeasureTheory.volume (closure ((wordUnion56 restored58) \ (wordUnion56 listed32)))=0 :=
  restored_minus_32_thin.null

#print axioms exact_partition
#print axioms source_counts
#print axioms early_root_dependent
#print axioms original_exclusions_thin
#print axioms restored_minus_32_thin
#print axioms restored_minus_32_null
end
end MF25.ChapterSix.RealHistory
end

-- Roster.lean
section
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection MF25.ChapterSix.RealHistory
def roster : Finset GateWord := insert Special20.word8 (insert GramTail.threeSquares restored58)
#print axioms roster
end MF25.ChapterSix.Table56
end
