import AffinePrefixMonotoneRoot
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact
namespace StructureCompetition.PrefixFamilies
open Set Filter Topology
noncomputable section
/-- A uniform interval argument gives an open target family whenever the cubic
is strictly monotone and the quadratic tests have opposite signs at its unique root. -/
theorem local_crossing {T : Type*} [TopologicalSpace T] (p0 : T)
    (lo hi : ℝ) (hle : lo ≤ hi)
    (B C D a b c : T×ℝ→ℝ)
    (cb : Continuous B) (cc : Continuous C) (cd : Continuous D)
    (ca : Continuous a) (cb' : Continuous b) (cc' : Continuous c)
    (hm : ∀ t∈Icc lo hi, B (p0,t)^2/40 < C (p0,t))
    (hD : ∀ t∈Icc lo hi, D (p0,t)=0)
    (hlo : c (p0,lo)<0) (hhi : 0<c (p0,hi)) :
    ∃ V : Set T, IsOpen V ∧ p0∈V ∧
      ∀ p∈V, ∃ t∈Icc lo hi, ∃ q,
        cub 20 (B (p,t)) (C (p,t)) (D (p,t)) q=0 ∧ qua (a (p,t)) (b (p,t)) (c (p,t)) q=0 := by
  have hmon : Continuous (fun pt=>C pt-B pt^2/40) := by fun_prop
  have near : ∀ᶠ p in 𝓝 p0, ∀ t∈Icc lo hi, B (p,t)^2/40 < C (p,t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have h : 0<C (p0,t)-B (p0,t)^2/40 := sub_pos.mpr (hm t ht)
    exact (hmon.continuousAt.eventually (lt_mem_nhds h)).mono fun _ h => sub_pos.mp h
  obtain ⟨U,hsub,hop,hp0⟩ := mem_nhds_iff.mp near
  let clamp : ℝ→ℝ := fun t=>max lo (min hi t)
  have clcont : Continuous clamp := by unfold clamp;fun_prop
  have clmem (t : ℝ) : clamp t∈Icc lo hi := ⟨le_max_left _ _,max_le hle (min_le_left _ _)⟩
  have cleq (t : ℝ) (ht : t ∈Icc lo hi) : clamp t=t := by
    unfold clamp
    rw [min_eq_right ht.2,max_eq_right ht.1]
  let p0' : U := ⟨p0,hp0⟩
  let F : U×ℝ→T×ℝ := fun p =>(p.1.val,clamp p.2)
  have cf : Continuous F := (continuous_subtypeVal.comp continuous_fst).prodMk (clcont.comp continuous_snd)
  obtain ⟨r,cr,hr⟩ := cubic_root_cont (B∘F) (C∘F) (D∘F)
    (cb.comp cf) (cc.comp cf) (cd.comp cf)
    (fun p=>hsub p.1.property _ (clmem _))
  have rz (t : ℝ) : r (p0',t)=0 := by
    have h0 := hD (clamp t) (clmem t)
    have inj := (cub20_strict (B (p0,clamp t)) (C (p0,clamp t)) (D (p0,clamp t))
      (hm _ (clmem t))).injective
    apply inj
    change cub 20 ((B∘F) (p0',t)) ((C∘F) (p0',t)) ((D∘F) (p0',t)) (r (p0',t)) =
      cub 20 (B (p0,clamp t)) (C (p0,clamp t)) (D (p0,clamp t)) 0
    rw [hr]
    simp [cub,h0]
  let G : U×ℝ→ℝ := fun p=>qua (a (F p)) (b (F p)) (c (F p)) (r p)
  have cg : Continuous G := by
    unfold G qua
    have aa := ca.comp cf
    have bb := cb'.comp cf
    have cc := cc'.comp cf
    fun_prop
  have g0lo : G (p0',lo)<0 := by
    change qua (a (p0,clamp lo)) (b (p0,clamp lo)) (c (p0,clamp lo)) (r (p0',lo))<0
    rw [cleq _ ⟨le_rfl,hle⟩,rz]
    simpa [qua] using hlo
  have g0hi : 0<G (p0',hi) := by
    change 0<qua (a (p0,clamp hi)) (b (p0,clamp hi)) (c (p0,clamp hi)) (r (p0',hi))
    rw [cleq _ ⟨hle,le_rfl⟩,rz]
    simpa [qua] using hhi
  let V' : Set U := {p | G (p,lo)<0 ∧ 0<G (p,hi)}
  have vo : IsOpen V' := by
    change IsOpen ({p : U | G (p,lo) < 0} ∩ {p : U | 0 < G (p,hi)})
    exact (isOpen_lt (cg.comp (continuous_id.prodMk continuous_const)) continuous_const).inter
      (isOpen_lt continuous_const (cg.comp (continuous_id.prodMk continuous_const)))
  let V := Subtype.val '' V'
  refine ⟨V,hop.isOpenMap_subtypeVal _ vo,⟨p0',⟨g0lo,g0hi⟩,rfl⟩,?_⟩
  rintro p ⟨p',hp',rfl⟩
  have cf' : Continuous (fun t=>G (p',t)) := cg.comp (continuous_const.prodMk continuous_id)
  obtain ⟨t,ht,hGt⟩ := intermediate_value_Icc hle cf'.continuousOn
    (show (0:ℝ)∈Icc (G (p',lo)) (G (p',hi)) from ⟨hp'.1.le,hp'.2.le⟩)
  refine ⟨t,ht,r (p',t),?_ ,?_⟩
  · have h := hr (p',t)
    change cub 20 (B (p'.val,clamp t)) (C (p'.val,clamp t)) (D (p'.val,clamp t)) (r (p',t))=0 at h
    rwa [cleq t ht] at h
  · change qua (a (p'.val,clamp t)) (b (p'.val,clamp t)) (c (p'.val,clamp t)) (r (p',t))=0 at hGt
    rwa [cleq t ht] at hGt
#print axioms local_crossing
end
end StructureCompetition.PrefixFamilies
