import SourceRows
namespace MF25.ChapterSix.HistoryJets.Oriented
open Set Polynomial MF25.ChapterSix.Quartic
noncomputable section
def rawLineGraph (f q:Pol) (d:Data) : Prop := normalized f ∧
  (∀ i:Fin 50, d.1 i=f.coeff (i.val+5)) ∧
  0<d.2.2.1 ∧ d.2.1 = -q.coeff 3 * d.2.2.1 ∧
  d.2.1^2+d.2.2.1^2=1 ∧ d.2.2.2=d.2.1*f.coeff 4+d.2.2.1*f.coeff 3
theorem rawLineGraph_realizes (f:Pol) (v:Params) (hn:normalized f) :
    rawLineGraph f (quart v) (lineData (project f,unitDir v)) := by
  let u := unitDir v
  have hu:‖u‖=1 := unitDir_norm v
  have hs : slopeDir v ≠ 0 := by
    intro eq;exact one_ne_zero (show (1:ℝ)=0 from congrArg Prod.fst eq)
  have h1 : 0<u.1 := by
    change 0<‖slopeDir v‖⁻¹ * 1
    rw [mul_one];exact inv_pos.mpr (norm_pos_iff.mpr hs)
  have h2 : u.2=(quart v).coeff 3*u.1 := by
    change ‖slopeDir v‖⁻¹ * (quart v).coeff 3 = (quart v).coeff 3 * (‖slopeDir v‖⁻¹ * 1)
    ring
  refine ⟨hn,?_,(div_pos h1 (len_pos hu)),?_,(makeNormal (project f) u hu).unit,?_⟩
  · intro i
    change (if i.val=50 then f.coeff 3 else _) = _
    rw [ite_eq_right (ne_of_lt i.isLt)]; rfl
  · change -u.2/len u= -(quart v).coeff 3 * (u.1/len u)
    rw [h2]; ring
  · have hy:(xyZ (project f)).2=f.coeff 3 := by rfl
    change (-u.2*(f.coeff 4)+u.1*(xyZ (project f)).2)/len u=_
    rw [hy]
    change _=(-u.2/len u)*f.coeff 4+(u.1/len u)*f.coeff 3
    ring
theorem rawLineGraph_unique {f q:Pol} {a b:Data} (ha:rawLineGraph f q a)
    (hb:rawLineGraph f q b) : a=b := by
  rcases a with ⟨h,p,r,c⟩;rcases b with ⟨h',p',r',c'⟩
  obtain ⟨_,hh,hr,hp,hu,hc⟩:=ha
  obtain ⟨_,hh',hr',hp',hu',hc'⟩:=hb
  dsimp only at hh hr hp hu hc hh' hr' hp' hu' hc'
  have u:(1+(q.coeff 3)^2)*r^2=1 := by rw [hp] at hu; nlinarith only [hu]
  have u':(1+(q.coeff 3)^2)*r'^2=1 := by rw [hp'] at hu'; nlinarith only [hu']
  have sq:r^2=r'^2:=mul_left_cancel₀ (by positivity : 1+(q.coeff 3)^2≠0) (u.trans u'.symm)
  have er:r=r' := le_antisymm ((sq_le_sq₀ hr.le hr'.le).mp sq.le) ((sq_le_sq₀ hr'.le hr.le).mp sq.ge)
  obtain rfl := er
  have ep:p=p' := hp.trans hp'.symm
  obtain rfl:=ep
  exact Prod.ext (funext fun i=>(hh i).trans (hh' i).symm) (Prod.ext rfl (Prod.ext rfl (hc.trans hc'.symm)))
theorem mem_source_image (d:Data) : d∈lineData '' incidence ↔
    ∃ l:TLabel,∃ w:Recording, rawLineGraph (tiltedOutput l (expandSource w)) (quart (expandSource w)) d := by
  constructor
  · rintro ⟨⟨z,u⟩,⟨l,v,hn,hz,hu⟩,rfl⟩
    change project (tiltedOutput l v)=z at hz
    change unitDir v=u at hu
    subst z;subst u
    exact ⟨l,packSource v,by rw [(recorded_source_rows l).restore,source_quartic_rows.restore];exact rawLineGraph_realizes _ v hn⟩
  · rintro ⟨l,w,h⟩
    let v:=expandSource w
    let f:=tiltedOutput l v
    have h' := rawLineGraph_realizes f v h.1
    exact ⟨(project f,unitDir v),⟨l,v,h.1,rfl,rfl⟩,rawLineGraph_unique h' h⟩
#print axioms mem_source_image
end
end MF25.ChapterSix.HistoryJets.Oriented
