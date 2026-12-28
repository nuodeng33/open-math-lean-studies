module

public import ARealIndexLocal.ChartCritical

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric Filter Topology Set
open MultiplicationBudget.ARealIndex.Sphere
noncomputable section

variable (d : Input ℝ)
def std (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (X d p.1 p.2.1,Y d p.1 p.2.1,Z d p.2.2)
def unstd (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (invU p.1 p.2.1,invW d p.1 p.2.1,invL d p.2.2)

theorem std_unstd (ht : d.T≠0) (p : ℝ × ℝ × ℝ) : std d (unstd d p)=p := by
  obtain ⟨hx,hy,hz⟩ := inv_coordinates d ht p.1 p.2.1 p.2.2
  exact Prod.ext hx (Prod.ext hy hz)

theorem unstd_std (ht : d.T≠0) (p : ℝ × ℝ × ℝ) : unstd d (std d p)=p := by
  have hs := Real.sqrt_ne_zero'.2 (abs_pos.mpr ht)
  unfold unstd std
  apply Prod.ext
  · change invU (X d p.1 p.2.1) (Y d p.1 p.2.1)=p.1
    unfold invU X Y S D
    split <;> field_simp [sqrt_two_ne] <;> rw [sqrt_two_sq] <;> ring
  apply Prod.ext
  · change invW d (X d p.1 p.2.1) (Y d p.1 p.2.1)=p.2.1
    unfold invW X Y S D
    split <;> field_simp [sqrt_two_ne] <;> rw [sqrt_two_sq] <;> ring
  · change invL d (Z d p.2.2)=p.2.2
    unfold invL Z
    field_simp [hs]
    ring

theorem std_smooth (p : ℝ × ℝ × ℝ) : ContDiffAt ℝ 2 (std d) p := by
  unfold std X Y Z S D
  split <;> fun_prop

theorem unstd_smooth (p : ℝ × ℝ × ℝ) : ContDiffAt ℝ 2 (unstd d) p := by
  unfold unstd invU invW invL
  split <;> fun_prop

theorem std_surface (ht : d.T≠0) (p : ℝ × ℝ × ℝ) (hp : d.constraint p.1 p.2.1 p.2.2=0) : surfaceEq (eta d) (std d p) := by
  have h := standard_equation d ht p.1 p.2.1 p.2.2
  unfold surfaceEq std
  dsimp only
  rw [h,hp]
  split <;> ring

def diskB (sg : ℝ) (p : ℝ × ℝ) := unstd d (diskBack (eta d) sg p)
def diskC (p : ℝ × ℝ × ℝ) := diskTo (std d p)
def ringB (m : ℝ) (p : ℝ × ℝ) := unstd d (ringBack (eta d) m p)
def ringC (m : ℝ) (p : ℝ × ℝ × ℝ) := ringTo m (std d p)

theorem diskB_surface (ht : d.T≠0) (hη : eta d<0) (sg : ℝ) (hsg : sg^2=1) (p : ℝ × ℝ) :
    d.constraint (diskB d sg p).1 (diskB d sg p).2.1 (diskB d sg p).2.2=0 :=
  from_standard d ht _ _ _ (diskBack_surface _ _ hη hsg p)

theorem ringB_surface (ht : d.T≠0) (hη : 0<eta d) (m : ℝ) (p : ℝ × ℝ) (hp : 0<rad2 p) :
    d.constraint (ringB d m p).1 (ringB d m p).2.1 (ringB d m p).2.2=0 :=
  from_standard d ht _ _ _ (ringBack_surface _ _ hη p hp)

theorem diskC_diskB (ht : d.T≠0) (sg : ℝ) (p : ℝ × ℝ) : diskC d (diskB d sg p)=p := by
  unfold diskC diskB
  rw [std_unstd d ht,diskTo_diskBack]

theorem diskB_diskC (ht : d.T≠0) (sg : ℝ) (hsg : sg^2=1) (p : ℝ × ℝ × ℝ)
    (hs : d.constraint p.1 p.2.1 p.2.2=0) (hsign : 0≤sg*(std d p).1) : diskB d sg (diskC d p)=p := by
  unfold diskB diskC
  rw [diskBack_diskTo _ _ _ (std_surface d ht p hs) hsg hsign,unstd_std d ht]

theorem ringC_ringB (ht : d.T≠0) (hη : 0<eta d) (m : ℝ) (p : ℝ × ℝ) (hp : 0<rad2 p) : ringC d m (ringB d m p)=p := by
  unfold ringC ringB
  rw [std_unstd d ht,ringTo_ringBack _ _ hη p hp]

theorem ringB_ringC (ht : d.T≠0) (hη : 0<eta d) (m : ℝ) (p : ℝ × ℝ × ℝ)
    (hs : d.constraint p.1 p.2.1 p.2.2=0) (hpos : 0<m+(std d p).1) : ringB d m (ringC d m p)=p := by
  unfold ringB ringC
  rw [ringBack_ringTo _ _ hη _ (std_surface d ht p hs) hpos,unstd_std d ht]

theorem diskB_smooth (sg : ℝ) (hη : eta d<0) (p : ℝ × ℝ) : ContDiffAt ℝ 2 (diskB d sg) p :=
  (unstd_smooth d _).comp p (diskBack_smooth _ _ hη p)

theorem ringB_smooth (m : ℝ) (hη : 0<eta d) (p : ℝ × ℝ) (hp : 0<rad2 p) : ContDiffAt ℝ 2 (ringB d m) p :=
  (unstd_smooth d _).comp p (ringBack_smooth _ _ hη p hp)

theorem diskC_smooth (p : ℝ × ℝ × ℝ) : ContDiffAt ℝ 2 (diskC d) p := by
  unfold diskC diskTo
  exact (std_smooth d p).snd

theorem ringC_smooth (m : ℝ) (p : ℝ × ℝ × ℝ) (h : 0<rad2 (std d p).2) : ContDiffAt ℝ 2 (ringC d m) p :=
  (ringTo_smooth m _ h).comp p (std_smooth d p)

end
end MultiplicationBudget.ARealIndexLocal
