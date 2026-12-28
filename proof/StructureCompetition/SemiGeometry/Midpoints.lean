module

public import StructureCompetition.SemiGeometry.Endpoints

/-! Choosing a point from a nonempty bounded-below interval without endpoint assumptions. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

def MidChoice (I : Set ℝ) (t : ℝ) :=
  ∃ a b, IsGLB I a ∧ IsLUB (I ∩ Iic (a+1)) b ∧ t = (a+b)/2

lemma mid_unique {I : Set ℝ} {u v : ℝ} (hu : MidChoice I u) (hv : MidChoice I v) : u = v := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hu
  obtain ⟨c,d,hc,hd,rfl⟩ := hv
  obtain rfl := ha.unique hc
  rw [hb.unique hd]

lemma mid_exists {I : Set ℝ} (hi : I.Nonempty) (hb : BddBelow I)
    (ho : OrdConnected I) : ∃ t ∈ I, MidChoice I t := by
  let a := sInf I
  let J := I ∩ Iic (a+1)
  let b := sSup J
  obtain ⟨x,hx,hx'⟩ := exists_lt_of_csInf_lt hi (lt_add_one a)
  have hxj : x ∈ J := ⟨hx,hx'.le⟩
  have hj : J.Nonempty := ⟨x,hxj⟩
  have ha : IsGLB I a := isGLB_csInf hi hb
  have hs : IsLUB J b := isLUB_csSup hj ⟨a+1,fun _ h => h.2⟩
  have hx₁ := ha.1 hx
  have hx₂ := hs.1 hxj
  refine ⟨(a+b)/2,?_,a,b,ha,hs,rfl⟩
  rcases (hx₁.trans hx₂).eq_or_lt with he|hl
  · rwa [show (a+b)/2 = x by linarith]
  obtain ⟨y,hy,hy'⟩ := exists_lt_of_csInf_lt hi (show a < (a+b)/2 by linarith)
  obtain ⟨z,hz,hz'⟩ := exists_lt_of_lt_csSup hj (show (a+b)/2 < b by linarith)
  exact ho.out hy hz.1 ⟨hy'.le,hz'.le⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {S : Set (E × ℝ)}

lemma semi_clipped (h : Semi (fun z => z ∈ S)) :
    Semi (fun z : (E × ℝ) × ℝ => (z.1.1,z.2) ∈ S ∧ z.2 ≤ z.1.2 + 1) :=
  (h.preimage ((PMap.fst.comp (PMap.fst (E := E × ℝ))).prod PMap.snd)).and
    (PMap.snd.scalar.le ((PMap.snd.comp PMap.fst).scalar.add (IsPoly.const _)))

theorem semi_mid (h : Semi (fun z => z ∈ S)) :
    Semi (fun z : E × ℝ => MidChoice (Above S z.1) z.2) := by
  let W := ((E × ℝ) × ℝ) × ℝ
  have hx : PMap (fun w : W => w.1.1.1) := PMap.fst.comp (PMap.fst.comp PMap.fst)
  have ht : IsPoly (fun w : W => w.1.1.2) := (PMap.snd.comp (PMap.fst.comp PMap.fst)).scalar
  have ha : PMap (fun w : W => w.1.2) := PMap.snd.comp PMap.fst
  have hb : PMap (fun w : W => w.2) := PMap.snd
  have hl := (semi_glb h).preimage (hx.prod ha)
  let R : Set ((E × ℝ) × ℝ) := {z | (z.1.1,z.2) ∈ S ∧ z.2 ≤ z.1.2 + 1}
  have hr := (semi_lub (S := R) (semi_clipped h)).preimage ((hx.prod ha).prod hb)
  have hm := ht.eq ((ha.scalar.add hb.scalar).mul (IsPoly.const (2:ℝ)⁻¹))
  exact (hl.and (hr.and hm)).exists_real.exists_real.congr (by
    intro z
    simp only [MidChoice,div_eq_mul_inv]
    rfl)

end

end StructureCompetition.SemiGeometry
