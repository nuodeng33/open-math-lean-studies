import Mathlib.Tactic
open Set
namespace ChapterSixVolume
noncomputable section
structure SevenRect where
  dlo : ℝ
  dhi : ℝ
  plo : ℝ
  phi : ℝ
  slo : ℝ
  shi : ℝ
  deriving Inhabited

def rects : Fin 10 → SevenRect := ![
  ⟨-159/100,-40/100,-1,1,20000/100000,30366/100000⟩,
  ⟨-40/100,30/100,-1,1,22894/100000,32075/100000⟩,
  ⟨30/100,55/100,-1,1,25198/100000,33322/100000⟩,
  ⟨55/100,95/100,-1,0,25713/100000,34760/100000⟩,
  ⟨55/100,95/100,0,1,25713/100000,34760/100000⟩,
  ⟨95/100,125/100,-1,-28/100,16134/100000,22572/100000⟩,
  ⟨95/100,125/100,-28/100,-5/100,28439/100000,35569/100000⟩,
  ⟨95/100,125/100,-5/100,1,19574/100000,24933/100000⟩,
  ⟨125/100,159/100,-1,-5/100,14422/100000,20801/100000⟩,
  ⟨125/100,159/100,-5/100,1,17100/100000,23513/100000⟩]

def rectContains (r : SevenRect) (d p : ℝ) : Prop :=
  d∈Icc r.dlo r.dhi ∧ p∈Icc r.plo r.phi

/-- All ten *actual* central rectangle ranges at published larger cone
constant C=11.23, including boundaries. Not the older six rectangles. -/
theorem rects_cover (d p : ℝ)
    (hd : d∈Icc (-159/100:ℝ) (159/100))
    (hp : p∈Icc (-1:ℝ) 1) :
    ∃ i, rectContains (rects i) d p := by
  rcases hd with ⟨hdl,hdh⟩
  rcases hp with ⟨hpl,hph⟩
  by_cases h0 : d ≤ -40/100
  · refine ⟨0,?_⟩; norm_num [rects,rectContains]; constructor <;> constructor <;> linarith
  by_cases h1 : d ≤ 30/100
  · refine ⟨1,?_⟩; norm_num [rects,rectContains]; constructor <;> constructor <;> linarith
  by_cases h2 : d ≤ 55/100
  · refine ⟨2,?_⟩; norm_num [rects,rectContains]; constructor <;> constructor <;> linarith
  by_cases h3 : d ≤ 95/100
  · by_cases h : p ≤ 0
    · refine ⟨3,?_⟩; norm_num [rects,rectContains]; constructor <;> constructor <;> linarith
    · refine ⟨4,?_⟩; norm_num [rects,rectContains]; constructor <;> constructor <;> linarith
  by_cases h4 : d ≤ 125/100
  · by_cases h : p ≤ -28/100
    · refine ⟨5,?_⟩; norm_num [rects,rectContains]; constructor <;> constructor <;> linarith
    · by_cases h' : p ≤ -5/100
      · refine ⟨6,?_⟩; norm_num [rects,rectContains]; constructor <;> constructor <;> linarith
      · refine ⟨7,?_⟩; norm_num [rects,rectContains]; constructor <;> constructor <;> linarith
  by_cases h : p ≤ -5/100
  · refine ⟨8,?_⟩; norm_num [rects,rectContains]; constructor <;> constructor <;> linarith
  · refine ⟨9,?_⟩; norm_num [rects,rectContains]; constructor <;> constructor <;> linarith

theorem rects_scale (i : Fin 10) : 0<(rects i).slo ∧ (rects i).slo<(rects i).shi := by
  fin_cases i <;> norm_num [rects]

/-- At a fixed point of the *actual* clipped scale update, both endpoint
signs force an interior point and therefore equality x5=s³. -/
theorem clipped_scale_eq {l r s x5 : ℝ} (hlr : l<r)
    (hs : s∈Icc l r)
    (hl : s=l → l^3<x5) (hr : s=r → x5<r^3)
    (hfix : max l (min r (s+x5-s^3)) = s) : x5=s^3 := by
  have hsi : l<s := by
    by_contra! h
    have e : s=l := le_antisymm h hs.1
    have hh := hl e
    have hm : l < min r (s+x5-s^3) := lt_min hlr (by rw [e]; linarith)
    rw [max_eq_right hm.le] at hfix
    exact (not_le_of_gt hm) (hfix.trans e).le
  have hsr : s<r := by
    by_contra! h
    have e : s=r := le_antisymm hs.2 h
    have hh := hr e
    have hm : s+x5-s^3<r := by rw [e]; linarith
    rw [min_eq_right hm.le] at hfix
    have h' : max l (s+x5-s^3)<r := max_lt hlr hm
    exact (not_le_of_gt h') (hfix.trans e).ge
  have hmin : min r (s+x5-s^3)=s := by
    rcases le_total l (min r (s+x5-s^3)) with h|h
    · rwa [max_eq_right h] at hfix
    · rw [max_eq_left h] at hfix; linarith
  rcases le_total r (s+x5-s^3) with h|h
  · rw [min_eq_left h] at hmin; linarith
  · rw [min_eq_right h] at hmin; linarith

#print axioms rects_cover
#print axioms clipped_scale_eq
end
end ChapterSixVolume
