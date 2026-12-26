import SixTau00Check
import SixTau00InputSound
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def sixTau00RowTerm (target:ℕ→ℝ) (i j:ℕ):ℝ :=
  (((sixTau00Braw.getD i #[]).getD j 0:ℤ):ℝ)/sixTau00Bden * target (sixTauEnds.getD j 0)

theorem sixTau00Bden_pos : 0<sixTau00Bden := by decide +kernel
theorem sixTau00S_pos : 0<sixTau00S := by decide +kernel

theorem sixTau00Accum_sound {s:GraphState} {target:ℕ→ℝ}
    {v:Fin 38→ℝ} {u:Fin sixTauK→ℝ} {models:ℕ→TaylorModel (Fin 38) (Fin sixTauK)}
    (hl:GraphLive sixTau00S v u target s models) (i:ℕ) (js:List ℕ) :
    ∀ {z z':FrozenDyadicJet} {m: TaylorModel (Fin 38) (Fin sixTauK)},
      (z.thaw 38 sixTauK).Sound sixTau00S m → z.a.size=38 →
      js.foldlM (fun z j=>do
        let e←sixTauEnds[j]?
        let a←s.lookup e
        let b:=DyadicIvl.ofFrac sixTau00S ((sixTau00Braw.getD i #[]).getD j 0) sixTau00Bden
        pure (z.add ((a.toJet 38 sixTauK).scale sixTau00S b 38 sixTauK) 38 sixTauK)) z=some z' →
      ∃ m', (z'.thaw 38 sixTauK).Sound sixTau00S m' ∧ z'.a.size=38 ∧
        m'.eval v u=m.eval v u+(js.map (sixTau00RowTerm target i)).sum := by
  induction js with
  | nil =>
    intro z z' m hm hsize hh
    simp at hh; subst z'
    exact ⟨m,hm,hsize,by simp⟩
  | cons j rest ih =>
    intro z z' m hm hsize hr
    let step:=fun (z:FrozenDyadicJet) (j:Nat)=>(do
      let e←sixTauEnds[j]?
      let a←s.lookup e
      let b:=DyadicIvl.ofFrac sixTau00S ((sixTau00Braw.getD i #[]).getD j 0) sixTau00Bden
      pure (z.add ((a.toJet 38 sixTauK).scale sixTau00S b 38 sixTauK) 38 sixTauK):Option FrozenDyadicJet)
    rw [List.foldlM_cons] at hr
    change ((sixTauEnds[j]?).bind (fun e=>(s.lookup e).bind (fun a=>some
      (z.add ((a.toJet 38 sixTauK).scale sixTau00S
        (DyadicIvl.ofFrac sixTau00S ((sixTau00Braw.getD i #[]).getD j 0) sixTau00Bden) 38 sixTauK) 38 sixTauK)))).bind
      (fun w=>rest.foldlM step w)=some z' at hr
    cases hj:sixTauEnds[j]? with
    | none=>simp only [hj,Option.bind_none,reduceCtorEq] at hr
    | some e=>
      cases ha:s.lookup e with
      | none=>simp only [hj,ha,Option.bind_some,Option.bind_none,reduceCtorEq] at hr
      | some a=>
        simp only [hj,ha,Option.bind_some] at hr
        let b:=DyadicIvl.ofFrac sixTau00S ((sixTau00Braw.getD i #[]).getD j 0) sixTau00Bden
        let q:ℝ:=(((sixTau00Braw.getD i #[]).getD j 0:ℤ):ℝ)/sixTau00Bden
        let w:=z.add ((a.toJet 38 sixTauK).scale sixTau00S b 38 sixTauK) 38 sixTauK
        let mw:=m.add ((models e).smul q)
        have hb:b.Holds sixTau00S q:=DyadicIvl.ofFrac_holds sixTau00Bden_pos
        have hw:(w.thaw 38 sixTauK).Sound sixTau00S mw:=by
          dsimp [w,mw]; rw [FrozenDyadicJet.add,thaw_freeze,FrozenDyadicJet.scale,thaw_freeze]
          exact DyadicJet.add_sound hm (DyadicJet.scale_sound sixTau00S_pos hb (FValue.cert_sound (hl e a ha).1))
        have hws:w.a.size=38:=by simp [w,FrozenDyadicJet.add,DyadicJet.freeze]
        have hr':rest.foldlM (fun z j=>do
          let e←sixTauEnds[j]?
          let a←s.lookup e
          let b:=DyadicIvl.ofFrac sixTau00S ((sixTau00Braw.getD i #[]).getD j 0) sixTau00Bden
          pure (z.add ((a.toJet 38 sixTauK).scale sixTau00S b 38 sixTauK) 38 sixTauK)) w=some z':=hr
        obtain ⟨m',hm',hs',he⟩:=ih hw hws hr'
        refine ⟨m',hm',hs',?_⟩
        rw [he,show mw.eval v u=m.eval v u+q*(models e).eval v u from by simp [mw,TaylorModel.add_eval,TaylorModel.smul_eval],
          (hl e a ha).2]
        have hj' : sixTauEnds.getD j 0=e:=by simp [Array.getD_eq_getD_getElem?,hj]
        simp [sixTau00RowTerm,hj',q,add_assoc]

theorem TaylorModel.linear_update_sub {m: TaylorModel (Fin 38) (Fin sixTauK)}
    (i:Fin 38) (r:ℝ) (v:Fin 38→ℝ) (u:Fin sixTauK→ℝ) :
    ({m with a:=Function.update m.a i (m.a i-r)}:TaylorModel (Fin 38) (Fin sixTauK)).eval v u
      = m.eval v u-r*v i := by
  have hs : ∑ j, Function.update m.a i (m.a i-r) j*v j =
      (∑ j,m.a j*v j)-r*v i := by
    calc
      _ = ∑ j,(m.a j*v j-(if j=i then r*v i else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h:j=i
        · subst j; simp; ring
        · simp [h]
      _ = _ := by rw [Finset.sum_sub_distrib]; simp
  unfold TaylorModel.eval TaylorModel.linear
  rw [hs]
  simp [TaylorModel.quadratic,TaylorModel.tails]
  ring

theorem sixTau00Radius_pos : ∀ i:Fin 12,
    0<(sixTau00Radius.getD i.val (0,1)).1 ∧ 0<(sixTau00Radius.getD i.val (0,1)).2 := by
  decide +kernel

/-- The original checked linear correction is an actual interval
enclosure of B*F(x) minus the real normalized internal radius. -/
theorem sixTau00Output_sound {s:GraphState} {target:ℕ→ℝ}
    {v:Fin 38→ℝ} {u:Fin sixTauK→ℝ} {models:ℕ→TaylorModel (Fin 38) (Fin sixTauK)}
    (hl:GraphLive sixTau00S v u target s models) (i:Fin 12) {z':FrozenDyadicJet}
    (hr:sixTau00OutputJet s i.val=some z') :
    ∃ m, (z'.thaw 38 sixTauK).Sound sixTau00S m ∧
      m.eval v u=(List.range 12 |>.map (sixTau00RowTerm target i.val)).sum
      -sixTau00PairReal (sixTau00Radius.getD i.val (0,1))*v ⟨26+i.val,by omega⟩ := by
  let init:=(FValue.scalar ⟨0,0⟩).toJet 38 sixTauK
  let m0: TaylorModel (Fin 38) (Fin sixTauK):=TaylorModel.constant 0
  let step:=fun (z:FrozenDyadicJet) (j:ℕ)=>(do
    let e←sixTauEnds[j]?
    let a←s.lookup e
    let b:=DyadicIvl.ofFrac sixTau00S ((sixTau00Braw.getD i.val #[]).getD j 0) sixTau00Bden
    pure (z.add ((a.toJet 38 sixTauK).scale sixTau00S b 38 sixTauK) 38 sixTauK) : Option FrozenDyadicJet)
  have hi:(init.thaw 38 sixTauK).Sound sixTau00S m0 :=
    FValue.cert_sound (show (FValue.scalar ⟨0,0⟩).Cert sixTau00S m0 from ⟨0,rfl,by simp [DyadicIvl.Holds]⟩)
  have his:init.a.size=38:=by simp [init,FValue.toJet]
  change ((List.range 12).foldlM step init).bind
    (fun z=>sixTau00Radius[i.val]?.bind (fun rad=>some {z with
      a:=z.a.set! (26+i.val) ((z.a.getD (26+i.val) ⟨0,0⟩).add (sixTau00OfPair rad).neg)}))=some z' at hr
  cases hacc:(List.range 12).foldlM step init with
  | none=>simp only [hacc,Option.bind_none,reduceCtorEq] at hr
  | some z=>
    cases hrad:sixTau00Radius[i.val]? with
    | none=>simp only [hacc,hrad,Option.bind_some,Option.bind_none,reduceCtorEq] at hr
    | some rad=>
      simp only [hacc,hrad,Option.bind_some,Option.some.injEq] at hr
      subst z'
      obtain ⟨m,hm,hsize,he⟩:=sixTau00Accum_sound hl i.val (List.range 12) hi his hacc
      let j:Fin 38:=⟨26+i.val,by omega⟩
      let r:ℝ:=sixTau00PairReal rad
      have rad_eq:sixTau00Radius.getD i.val (0,1)=rad:=by simp [Array.getD_eq_getD_getElem?,hrad]
      have hradpos:0<rad.2:=by rw [←rad_eq]; exact (sixTau00Radius_pos i).2
      have hri:(sixTau00OfPair rad).Holds sixTau00S r:=DyadicIvl.ofFrac_holds hradpos
      have hneg: (sixTau00OfPair rad).neg.Holds sixTau00S (-r):=by
        exact ⟨by simpa [DyadicIvl.neg,DyadicIvl.Holds] using neg_le_neg hri.2,
          by simpa [DyadicIvl.neg,DyadicIvl.Holds] using neg_le_neg hri.1⟩
      refine ⟨{m with a:=Function.update m.a j (m.a j-r)},⟨hm.1,?_,hm.2.2.1,hm.2.2.2⟩,?_⟩
      · intro k
        by_cases hk:k=j
        · subst k
          have hj:j.val<z.a.size:=by rw [hsize]; exact j.isLt
          change ((z.a.set! j.val ((z.a.getD j.val ⟨0,0⟩).add (sixTau00OfPair rad).neg)).getD j.val ⟨0,0⟩).Holds sixTau00S (Function.update m.a j (m.a j-r) j)
          rw [Array.getD_eq_getD_getElem?,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt hj]
          simp only [Option.getD_some,Function.update_self]
          rw [sub_eq_add_neg]
          exact DyadicIvl.add_holds (hm.2.1 j) hneg
        · have hjk:j.val≠k.val:=by intro hh; exact hk (Fin.ext hh.symm)
          change ((z.a.set! j.val ((z.a.getD j.val ⟨0,0⟩).add (sixTau00OfPair rad).neg)).getD k.val ⟨0,0⟩).Holds sixTau00S (Function.update m.a j (m.a j-r) k)
          have hkSound:=hm.2.1 k
          change (z.a.getD k.val ⟨0,0⟩).Holds sixTau00S (m.a k) at hkSound
          simpa only [Array.getD_eq_getD_getElem?,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne hjk,Function.update_of_ne hk] using hkSound
      · rw [TaylorModel.linear_update_sub,he,TaylorModel.constant_eval,zero_add,rad_eq]

#print axioms sixTau00Accum_sound
#print axioms sixTau00Output_sound
end
end ChapterSixVolume
