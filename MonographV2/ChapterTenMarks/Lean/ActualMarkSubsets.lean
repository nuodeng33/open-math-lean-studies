import MarkPattern
import ChamberRootList
namespace Chapter10.WeakJacobian.Paper.Pert
open Set Filter Topology Perturbed.Five StructureCompetition.SevenMarks
noncomputable section
open Classical
theorem actual_prescribed_marks :
    ∃ (f:Fin 7→ℝ)(u:Fin 7→Raw45→ℝ),StrictMono f ∧
    (∀ i, Example.R true (f i)=0) ∧
    (∀ i,StructureCompetition.Transition45.Branch rootResidual 0 baseR (f i) (u i)) ∧
    (∀ i,AnalyticAt ℝ (u i) baseR) ∧
    (∀ S : Finset (Fin 7),S.card≤4→∀ U∈𝓝 baseR,∃ x∈U,
      (∀ i,movingNormal (u i) x=0 ↔ i∈S) ∧
      (∀ t:Option ℝ,t∈(rawData x).positions ↔ ∃ i∈S,t=some (u i x)) ∧
      (rawData x).positions.ncard=S.card) ∧
    (rawData baseR).positions.ncard=7 :=by
  obtain ⟨f,fm,fr,fb⟩:=exist_all_roots
  choose u ha hb using fun i=>real_root_branch (f i) (fr i)
  let F:Fin 7→Raw45→ℝ:=fun i=>movingNormal (u i)
  have an(i:Fin 7):AnalyticAt ℝ (F i) baseR:=movingNormal_analytic _ (fr i) _ (ha i) (hb i).start
  have z(i:Fin 7):F i baseR=0:=by
    change movingNormal (u i) baseR=0
    rw [moving_factor,coeffFive_zero];simp
  have five:∀ᶠ x in 𝓝 baseR, ∀ v:Fin 5→Fin 7, StrictMono v →
      (∀ j,F (v j) x=0)→∀ i,F i x=0:=by
    apply eventually_all.mpr
    intro v
    by_cases hv:StrictMono v
    · exact (five_zeros_eventually f fb fr u ha (fun i=>(hb i).start) v hv).mono fun _ h _=>h
    · exact .of_forall fun _ hh=>(hv hh).elim
  have op(v:Fin 5→Fin 7)(hv:StrictMono v):∀ᶠ x in 𝓝 baseR,
      Filter.map (markMap F v) (𝓝 x)=𝓝 (markMap F v x):=
    mark_open_near F v an (five_moving_directions f fb fr u ha (fun i=>(hb i).start) v hv)
  have complete:=complete_mark_list f fm fr u hb
  have inj:∀ᶠ x in 𝓝 baseR, Function.Injective (fun i=>u i x):=by
    have sep(i j:Fin 7):∀ᶠ x in 𝓝 baseR, i≠j→u i x≠u j x:=by
      by_cases ne:i=j
      · exact .of_forall (fun _ h=>(h ne).elim)
      · have e : u i baseR-u j baseR≠0:=by rw[(hb i).start,(hb j).start];exact sub_ne_zero.mpr (fm.injective.ne ne)
        exact (((hb i).cont.sub (hb j).cont).eventually (isOpen_ne.mem_nhds e)).mono fun _ h _=>sub_ne_zero.mp h
    filter_upwards [eventually_all.mpr fun i=>eventually_all.mpr (sep i)] with x h
    intro i j e
    by_contra n
    exact h i j n e
  have card(x:Raw45)(S:Finset (Fin 7))(ix:Function.Injective (fun i=>u i x))
      (eq:∀ t:Option ℝ,t∈(rawData x).positions ↔ ∃ i∈S,t=some (u i x)):
      (rawData x).positions.ncard=S.card:=by
    have e:(rawData x).positions=↑(S.image (fun i=>some (u i x))):=by
      ext t;rw [eq,Finset.mem_coe,Finset.mem_image]
      exact exists_congr (fun i=>and_congr_right (fun _=>eq_comm))
    rw [e,Set.ncard_coe_finset,Finset.card_image_of_injective _ (fun _ _ e=>ix (Option.some.inj e))]
  refine ⟨f,u,fm,fr,hb,ha,?_,?_⟩
  · intro S hs U hu
    let A:=U∩{x|(∀ t:Option ℝ,t∈(rawData x).positions ↔ ∃ i,t=some (u i x) ∧ F i x=0) ∧ Function.Injective (fun i=>u i x)}
    obtain ⟨x,hx,fx⟩:=realize_mark_pattern F S hs z an op five A (inter_mem hu (complete.and inj))
    have ex(t:Option ℝ):t∈(rawData x).positions ↔ ∃ i∈S,t=some (u i x):=by
      rw [hx.2.1 t]
      simp_rw [fx]
      exact exists_congr (fun _=>and_comm)
    exact ⟨x,hx.1,fx,ex,card _ _ hx.2.2 ex⟩
  · have ex(t:Option ℝ):t∈(rawData baseR).positions ↔ ∃ i∈(Finset.univ:Finset (Fin 7)),t=some (u i baseR):=by
      rw [complete.self_of_nhds t]
      simp only [Finset.mem_univ,true_and]
      exact exists_congr (fun i=>by simp only [show movingNormal (u i) baseR=0 from z i,and_true])
    rw [card _ _ inj.self_of_nhds ex];decide
#print axioms actual_prescribed_marks
end
end Chapter10.WeakJacobian.Paper.Pert
