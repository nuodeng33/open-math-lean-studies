import RibbonCore
namespace KSRibbon

variable {R : Type} [Ring R] {p q f g : R}

def defect (p q : R) := (p-q)^2

theorem defect_comm (hp : p*p=p) (hq : q*q=q) : Commute (defect p q) p := by
  have hs : (p-q)^2=p+q-p*q-q*p := by
    calc
      _ = p*p+q*q-p*q-q*p := by noncomm_ring
      _ = _ := by rw [hp,hq]
  show (p-q)^2*p=p*(p-q)^2
  have ht : p*(p*q)=p*q := by rw [← mul_assoc,hp]
  rw [hs]
  noncomm_ring [hp,ht]

theorem reverse_defect (p q : R) : defect p q = defect q p := by
  unfold defect
  noncomm_ring

theorem two_corners (hp : p*p=p) (hq : q*q=q) :
    p*q*p=(1-defect p q)*p := by
  have hs : defect p q=p+q-p*q-q*p := by
    calc
      _ = p*p+q*q-p*q-q*p := by unfold defect; noncomm_ring
      _ = _ := by rw [hp,hq]
  rw [hs]
  noncomm_ring [hp]

structure Reflex (p q f g : R) : Prop where
  hp : p*p=p
  hq : q*q=q
  fwd : q*f=f*p
  back : p*g=g*q
  fg : f*g=(defect p q)^2
  gf : g*f=(defect p q)^2

theorem identity_row (h : Reflex p q f g) :
     q*p*((1+defect p q)*p*q)+f*p*(g*q)=q := by
  have D : Commute (1+defect p q) p :=
    (Commute.one_left _).add_left (defect_comm h.hp h.hq)
  have V : Commute (1+defect p q) q := by
    rw [reverse_defect]
    exact (Commute.one_left _).add_left (defect_comm h.hq h.hp)
  have A : q*p*((1+defect p q)*p*q)=(1+defect p q)*(q*p*q) := by
    rw [← mul_assoc,← mul_assoc,← (V.mul_right D).eq,mul_assoc (1+_),
        mul_assoc q p p,h.hp,mul_assoc]
  have B : f*p*(g*q)=(defect p q)^2*q := by
    rw [← mul_assoc,mul_assoc f p g,h.back,← mul_assoc,h.fg,mul_assoc,h.hq]
  rw [A,B,two_corners h.hq h.hp,← reverse_defect]
  noncomm_ring

theorem identity_left (h : Reflex p q f g) :
    (1+defect p q)*p*q*(q*p)=(1-(defect p q)^2)*p := by
  rw [← mul_assoc,mul_assoc (_*p) q q,h.hq,
    mul_assoc (1+_) p q,mul_assoc (1+_), two_corners h.hp h.hq]
  noncomm_ring

theorem identity_right (h : Reflex p q f g) :
    g*q*(f*p)=(defect p q)^2*p := by
  rw [← mul_assoc,mul_assoc g q f,h.fwd,← mul_assoc,h.gf,mul_assoc,h.hp]

theorem identity_upper (h : Reflex p q f g) :
    (1+defect p q)*p*q*(f*p)=(1+defect p q)*(p*f*p) := by
  rw [← mul_assoc,mul_assoc (_*p) q f,h.fwd,← mul_assoc,
     mul_assoc (_*f) p p,h.hp,mul_assoc (1+_) p f,mul_assoc (1+_)]

theorem identity_lower (h : Reflex p q f g) :
    g*q*(q*p)=p*g*p := by
  rw [← mul_assoc,mul_assoc g q q,h.hq,h.back]

end KSRibbon