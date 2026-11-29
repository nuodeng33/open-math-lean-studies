import MatrixCertificates.MultiplicationWireTranslation
import MatrixCertificates.MultiplicationGenericExact

/-! Intrinsic density on the fivefold-root slice. A translate of the slice
meets the global principal open of exact chart membership. We use the
centroid and leading coefficient as two independent regular parameters,
so the pullback of its exceptional equation is polynomial. -/
namespace MultiplicationBudget.FivefoldSlice
open Polynomial Filter Topology Fivefold
noncomputable section

def slice : Set Vec := {v | v 32≠0 ∧ ∀ i : Fin 33, i.val<5 → v i=0}
abbrev Slice := {v : Vec // v∈slice}
/-- Actual chart outputs which themselves lie on the fivefold slice. -/
def exactSlice : Set Slice := {v | v.val ∈ Classify32.dominantOutputs}

private theorem coeffs_inj {p q : ℝ[X]} (dp : p.natDegree≤32) (dq : q.natDegree≤32)
    (eq : Fivefold.coeffs p=Fivefold.coeffs q) : p=q := by
  ext i
  by_cases hi : i<33
  · exact congrFun eq ⟨i,hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt (dp.trans_lt (by omega : 32 < i)),
        coeff_eq_zero_of_natDegree_lt (dq.trans_lt (by omega : 32 < i))]

private theorem realize (v : Vec) (lead : v 32≠0) :
    ∃ p : ℝ[X], p.natDegree=32 ∧ Fivefold.coeffs p=v := by
  let p := Degree30.readPoly (List.ofFn v)
  have e (i : Fin 33) : p.coeff i=v i := by
    change (Degree30.readPoly (List.ofFn v)).coeff i=_
    rw [Degree30.read_coeff,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt)]
    simp only [Option.getD_some,List.getElem_ofFn]
  refine ⟨p,Nat.le_antisymm ?_ (le_natDegree_of_ne_zero ((e 32) ▸ lead)),funext e⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  change (Degree30.readPoly (List.ofFn v)).coeff i=0
  rw [Degree30.read_coeff,List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]; rfl

abbrev Params := Fin 28→ℝ

/-- The coordinates are coefficients 5 through 30, the negative root
centroid, and the leading coefficient. On the exact-degree slice the last
is nonzero; coefficient 31 is 32 times the product of the last two. -/
def pack {K : Type*} [CommRing K] (z : Fin 28→K) (i : Fin 33) : K :=
  if i.val<5 then 0 else if i.val=31 then 32*z 26*z 27 else if h : i.val<31 then z ⟨i.val-5,by omega⟩ else z 27

private def unpack (v : Vec) (i : Fin 28) : ℝ :=
  if i.val=26 then offset v else if i.val=27 then v 32 else v ⟨i.val+5,by omega⟩

private theorem pack_mem (z : Params) (h : z 27≠0) : pack z∈slice := by
  exact ⟨h,fun i lo=>by simp only [pack,if_pos lo]⟩

private theorem pack_unpack (v : Vec) (h : v∈slice) : pack (unpack v)=v := by
  obtain ⟨lead,zeros⟩ := h
  funext i
  by_cases lo : i.val<5
  · rw [pack,if_pos lo,zeros i lo]
  by_cases h31 : i.val=31
  · obtain rfl : i=(31:Fin 33) := Fin.ext h31
    change 32*(v 31/(32*v 32))*v 32=v 31
    field_simp
  by_cases h32 : i.val=32
  · obtain rfl : i=(32:Fin 33) := Fin.ext h32
    rfl
  have lt : i.val<31 := by omega
  simp only [pack,if_neg lo,if_neg h31,dif_pos lt,unpack,
    if_neg (by omega : i.val-5≠26),if_neg (by omega : i.val-5≠27)]
  congr 1
  apply Fin.ext
  dsimp only
  omega

private theorem offset_pack (z : Params) (nz : z 27≠0) : offset (pack z)=z 26 := by
  change 32*z 26*z 27/(32*z 27)=z 26
  field_simp

private theorem pack_cont : Continuous (pack (K:=ℝ)) := by
  apply continuous_pi; intro i
  by_cases low : i.val<5 <;> by_cases eq : i.val=31 <;> by_cases lt : i.val<31 <;> simp [pack,low,eq,lt] <;> fun_prop

open private MultiplicationBudget.Fivefold.liftVec MultiplicationBudget.Fivefold.lift_cont
  MultiplicationBudget.Fivefold.lift_outputs MultiplicationBudget.Fivefold.corrected
  MultiplicationBudget.Fivefold.corrected_coeffs MultiplicationBudget.Fivefold.translate
  MultiplicationBudget.Fivefold.translate_coeffs MultiplicationBudget.Fivefold.translate_top
  MultiplicationBudget.Fivefold.top_ne from MatrixCertificates.MultiplicationFivefold

private def symbolicLift {K : Type*} [CommRing K] (t l : K) (a : Fin 33→K) (z : Fin 28→K) (j : Fin 33) : K :=
  ∑ i : Fin 33, (pack z i+l*(z 26^(4-i.val)*(Nat.choose 4 i.val:K))+a i)*
      ((-t)^(i.val-j.val)*(Nat.choose i.val j.val:K))

private def pullback (H : GenericExact.Relation) (t l : ℝ) (a : ℝ[X]) : MvPolynomial (Fin 28) ℝ :=
  MvPolynomial.bind₁ (symbolicLift (MvPolynomial.C t) (MvPolynomial.C l)
    (fun i=>MvPolynomial.C (a.coeff i)) (fun j=>MvPolynomial.X j)) H

private theorem eval_pullback (H : GenericExact.Relation) (t l : ℝ) (a : ℝ[X]) (z : Params)
    (nz : z 27≠0) :
    MvPolynomial.eval z (pullback H t l a)=
      MvPolynomial.eval (MultiplicationBudget.Fivefold.liftVec t l a (pack z)) H := by
  change MvPolynomial.eval₂Hom (RingHom.id ℝ) z (MvPolynomial.bind₁ _ H)=_
  rw [MvPolynomial.eval₂Hom_bind₁]
  congr 2; funext j
  change MvPolynomial.eval z (symbolicLift (MvPolynomial.C t) (MvPolynomial.C l)
    (fun i=>MvPolynomial.C (a.coeff i)) (fun i=>MvPolynomial.X i) j)=_
  have evalPack (i : Fin 33) : MvPolynomial.eval z (pack (fun i=>MvPolynomial.X i) i)=pack z i := by
    by_cases low : i.val<5 <;> by_cases eq : i.val=31 <;> by_cases lt : i.val<31 <;> simp [pack,low,eq,lt]
  simp only [symbolicLift,map_sum,map_add,map_mul,map_neg,map_pow,map_natCast,MvPolynomial.eval_X,
    MvPolynomial.eval_C,evalPack,MultiplicationBudget.Fivefold.liftVec,MultiplicationBudget.Fivefold.translate,
    MultiplicationBudget.Fivefold.corrected,offset_pack z nz]

private theorem inverse_exact (p : ℝ[X]) (dp : p.natDegree=32) (t l : ℝ) (a : ℝ[X]) (da : a.natDegree≤2)
    (h : MultiplicationBudget.Fivefold.liftVec t l a (Fivefold.coeffs p) ∈ GenericExact.normalizedUnion) :
    Fivefold.coeffs p∈Classify32.dominantOutputs := by
  let f := p+C l*(X+C (offset (Fivefold.coeffs p)))^4+a
  have dk : (C l*(X+C (offset (Fivefold.coeffs p)))^4).natDegree≤4 := by compute_degree!
  have eq (i : ℕ) (hi : 4 < i) : f.coeff i=p.coeff i := by
    simp only [f,coeff_add,coeff_eq_zero_of_natDegree_lt (dk.trans_lt hi),
      coeff_eq_zero_of_natDegree_lt (da.trans_lt (by omega : 2 < i)),add_zero]
  have nz := MultiplicationBudget.Fivefold.top_ne p dp
  have dF : f.natDegree=32 := by
    apply Nat.le_antisymm ((natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans (max_le dp.le (by omega))) (by omega)))
    exact le_natDegree_of_ne_zero (show f.coeff 32≠0 by rw [eq 32 (by decide)]; exact nz)
  have e : MultiplicationBudget.Fivefold.liftVec t l a (Fivefold.coeffs p)=Fivefold.coeffs (taylor (-t) f) := by
    rw [MultiplicationBudget.Fivefold.liftVec,MultiplicationBudget.Fivefold.corrected_coeffs]
    exact (MultiplicationBudget.Fivefold.translate_coeffs (-t) f dF.le).symm
  rw [e] at h
  have D : (taylor (-t) f).natDegree=32 := (natDegree_taylor ..).trans dF
  obtain ⟨_,s,z,hh⟩ := (GenericExact.dominant_iff _).mpr ⟨MultiplicationBudget.Fivefold.top_ne _ D,h⟩
  have wireEq : taylor (-t) f=Rank32.wire s (fun i=>C (z i)) X :=
    coeffs_inj D.le (Rank32.wire_degree s z) (funext hh)
  obtain ⟨z',trans⟩ := WireTranslation.taylor_wire s z t
  rw [←wireEq,taylor_taylor,add_neg_cancel,taylor_zero] at trans
  have good : (Rank32.wire s (fun i=>C (z' i)) X).coeff 32≠0 :=
    trans ▸ MultiplicationBudget.Fivefold.top_ne f dF
  obtain ⟨z'',restored⟩ := add_centroid_quartic s z' (-l) (-a) (by simpa only [natDegree_neg] using da) good
  have off : offset (Fivefold.coeffs f)=offset (Fivefold.coeffs p) := by
    change f.coeff 31/(32*f.coeff 32)=_
    rw [eq 31 (by decide),eq 32 (by decide)]; rfl
  have final : Rank32.wire s (fun i=>C (z'' i)) X=p := by
    rw [restored,←trans,off]
    simp only [f,map_neg]; ring
  exact ⟨nz,s,z'',fun i=>by rw [final]; rfl⟩

/-- On a nonempty principal open in the 28 fivefold-slice parameters,
ambient closure of the three charts is already exact chart membership. -/
theorem principal_fivefold_exact :
    ∃ G : MvPolynomial (Fin 28) ℝ, G≠0 ∧ ∀ z : Params, MvPolynomial.eval z G≠0 →
      z 27≠0 ∧ (pack z∈closure Classify32.dominantOutputs ↔ pack z∈Classify32.dominantOutputs) := by
  classical
  obtain ⟨H,hH,exactAt⟩ := GenericExact.full_generic_exact
  have ambient : ∃ v : Vec, v 32≠0 ∧ MvPolynomial.eval v H≠0 := by
    by_contra! miss
    apply mul_ne_zero (MvPolynomial.X_ne_zero (32:Fin 33)) hH
    apply MvPolynomial.funext
    intro v; by_cases h : v 32=0
    · simp only [map_mul,MvPolynomial.eval_X,h,zero_mul,map_zero]
    · simp only [map_mul,miss v h,mul_zero,map_zero]
  obtain ⟨v,lead,ev⟩ := ambient
  obtain ⟨p,dp,cp⟩ := realize v lead
  obtain ⟨t,l,r,a,dr,five,da,repr⟩ := normalize p dp
  have sl : Fivefold.coeffs r∈slice :=
    ⟨MultiplicationBudget.Fivefold.top_ne r dr,fun i hi => (X_pow_dvd_iff.mp five) i hi⟩
  have z27 : unpack (Fivefold.coeffs r) 27≠0 := sl.1
  have witness : MvPolynomial.eval (unpack (Fivefold.coeffs r)) (pullback H t l a)≠0 := by
    rw [eval_pullback _ _ _ _ _ z27,pack_unpack _ sl,
      MultiplicationBudget.Fivefold.liftVec,MultiplicationBudget.Fivefold.corrected_coeffs,←repr,
      ← MultiplicationBudget.Fivefold.translate_coeffs _ _ (by simpa only [natDegree_taylor] using dp.le),
      taylor_taylor,neg_add_cancel,taylor_zero,cp]
    exact ev
  have ng : pullback H t l a≠0 := fun eq=>witness (by rw [eq,map_zero])
  refine ⟨MvPolynomial.X 27*pullback H t l a,mul_ne_zero (MvPolynomial.X_ne_zero _) ng,?_⟩
  intro z reg
  rw [map_mul,MvPolynomial.eval_X,mul_ne_zero_iff] at reg
  obtain ⟨nz,good⟩ := reg
  refine ⟨nz,⟨?_,fun h=>subset_closure h⟩⟩
  intro cl
  let w := pack z
  have w32 : w 32≠0 := nz
  obtain ⟨q,dq,cq⟩ := realize w w32
  have full := closure_mono (MultiplicationBudget.Fivefold.lift_outputs t l a da)
    (mem_closure_image (MultiplicationBudget.Fivefold.lift_cont t l a w w32) cl)
  have liftedLead : MultiplicationBudget.Fivefold.liftVec t l a w (Fin.last 32)≠0 := by
    change (∑ i : Fin 33, MultiplicationBudget.Fivefold.corrected l a w i*((-t)^(i.val-32)*(i.val.choose 32:ℝ)))≠0
    rw [Finset.sum_eq_single (Fin.last 32)]
    · have a32 := coeff_eq_zero_of_natDegree_lt (da.trans_lt (by decide : 2<32))
      simpa only [MultiplicationBudget.Fivefold.corrected,Fin.val_last,Nat.sub_self,pow_zero,Nat.choose_self,
        Nat.cast_one,mul_one,show Nat.choose 4 32=0 by decide,Nat.cast_zero,mul_zero,add_zero,a32] using w32
    · intro j _ ne
      have lt : j.val<32 := by
        have n : j.val≠32 := fun eq=>ne (Fin.ext eq)
        omega
      simp [Nat.choose_eq_zero_of_lt lt]
    · simp
  have inCharts := (exactAt _ liftedLead (eval_pullback H t l a z nz ▸ good)).1.mp full
  change w∈Classify32.dominantOutputs
  rw [←cq] at inCharts ⊢
  exact inverse_exact q dq t l a da inCharts

private theorem principal_dense (G : MvPolynomial (Fin 28) ℝ) (ne : G≠0) :
    Dense {z : Params | MvPolynomial.eval z G≠0} := by
  intro z
  by_contra miss
  apply ne
  apply Dimension.zero_of_vanish_on_open _ isClosed_closure.isOpen_compl ⟨z,miss⟩
  intro v outside; by_contra nz
  exact outside (subset_closure (show v∈{y : Params | MvPolynomial.eval y G≠0} from nz))

private theorem dense_from_principal (G : MvPolynomial (Fin 28) ℝ) (ne : G≠0)
    (good : ∀ z : Params, z 27≠0 → MvPolynomial.eval z G≠0 → pack z∈Classify32.dominantOutputs) :
    Dense exactSlice := by
  classical
  let A := {z : Params | MvPolynomial.eval z (MvPolynomial.X 27*G)≠0}
  have den : Dense A := principal_dense _ (mul_ne_zero (MvPolynomial.X_ne_zero _) ne)
  have inc : (pack (K:=ℝ)) '' A ⊆ ((↑) : Slice→Vec) '' exactSlice := by
    rintro _ ⟨z,h,rfl⟩
    change MvPolynomial.eval z (MvPolynomial.X 27*G)≠0 at h
    rw [map_mul,MvPolynomial.eval_X,mul_ne_zero_iff] at h
    exact ⟨⟨pack z,pack_mem z h.1⟩,good z h.1 h.2,rfl⟩
  intro v
  rw [closure_subtype]
  apply closure_mono inc
  exact image_closure_subset_closure_image pack_cont ⟨unpack v.val,den _,pack_unpack _ v.property⟩

/-- The closure in this equivalence is the topology on the exact-degree
fivefold-root slice itself. In particular the approximating wire outputs
have the same five zero coordinates. -/
theorem dSix_eq_32_iff_intrinsic_fivefold : dSix=32 ↔ Dense exactSlice := by
  constructor
  · intro h
    obtain ⟨G,ne,exactAt⟩ := principal_fivefold_exact
    apply dense_from_principal G ne
    intro z nonzero nz
    have ambient := Classify32.six_dense_iff_three_charts.mp (dSix_eq_thirty_two_iff.mp h) (pack z)
      (show pack z (Fin.last 32)≠0 from nonzero)
    exact (exactAt z nz).2.mp ambient
  · intro den
    apply dSix_eq_32_iff_fivefold.mpr
    intro p degree five
    have hs : Fivefold.coeffs p∈slice :=
      ⟨MultiplicationBudget.Fivefold.top_ne p degree,fun i hi => (X_pow_dvd_iff.mp five) i hi⟩
    have h := den ⟨Fivefold.coeffs p,hs⟩
    rw [closure_subtype] at h
    exact closure_mono (show ((↑) : Slice→Vec) '' exactSlice ⊆ Classify32.dominantOutputs from
      fun _ ⟨v,m,e⟩ => e ▸ m) h

theorem six_dense_iff_intrinsic_fivefold : SixDenseAt 32 ↔ Dense exactSlice :=
  dSix_eq_thirty_two_iff.symm.trans dSix_eq_32_iff_intrinsic_fivefold

/-- It suffices that the exact fivefold targets on one nonempty principal
open of the 28-parameter slice have actual chart witnesses. -/
theorem dSix_eq_32_iff_principal_slice :
    dSix=32 ↔ ∃ G : MvPolynomial (Fin 28) ℝ, G≠0 ∧ ∀ z : Params,
      z 27≠0 → MvPolynomial.eval z G≠0 → pack z∈Classify32.dominantOutputs := by
  constructor
  · intro h
    obtain ⟨G,ne,exactAt⟩ := principal_fivefold_exact
    refine ⟨G,ne,fun z nz reg => (exactAt z reg).2.mp ?_⟩
    exact Classify32.six_dense_iff_three_charts.mp (dSix_eq_thirty_two_iff.mp h) (pack z) nz
  · rintro ⟨G,ne,cover⟩
    exact dSix_eq_32_iff_intrinsic_fivefold.mpr (dense_from_principal G ne cover)

/-- Relative open gaps on the fivefold slice decide the negative alternative. -/
theorem dSix_eq_30_iff_relative_fivefold_hole :
    dSix=30 ↔ ∃ U : Set Slice, IsOpen U ∧ U.Nonempty ∧ Disjoint U exactSlice := by
  classical
  rw [show dSix=30 ↔ ¬dSix=32 by rcases dSix_eq_thirty_or_thirty_two with h|h <;> omega,
    dSix_eq_32_iff_intrinsic_fivefold]
  constructor
  · intro fail
    obtain ⟨v,absent⟩ : ∃ v : Slice, v∉closure exactSlice := by
      by_contra! h; exact fail h
    exact ⟨(closure exactSlice)ᶜ,isClosed_closure.isOpen_compl,⟨v,absent⟩,
      Set.disjoint_left.mpr (fun _ out hit=>out (subset_closure hit))⟩
  · rintro ⟨U,opn,ne,dis⟩ den
    obtain ⟨v,inside,hU⟩ := den.exists_mem_open opn ne
    exact Set.disjoint_left.mp dis hU inside

#print axioms principal_fivefold_exact
#print axioms dSix_eq_32_iff_intrinsic_fivefold
#print axioms six_dense_iff_intrinsic_fivefold
#print axioms dSix_eq_32_iff_principal_slice
#print axioms dSix_eq_30_iff_relative_fivefold_hole
end
end MultiplicationBudget.FivefoldSlice