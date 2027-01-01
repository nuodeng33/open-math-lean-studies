namespace BannerCount

theorem powers (a b c d e f : Int)
    (a₀ : a=3^1+1-4) (b₀ : b=3^2+1-4) (c₀ : c=3^3+1-22)
    (d₀ : d=3^4+1-64) (e₀ : e=3^5+1-224) (f₀ : f=3^6+1-784) :
    a=0 ∧ b=6 ∧ c=6 ∧ d=18 ∧ e=20 ∧ f=-54 := by
  subst a b c d e f
  decide

theorem recovered (a b c d e f A B C D E F : Int)
    (a₀ : a=3^1+1-4) (b₀ : b=3^2+1-4) (c₀ : c=3^3+1-22)
    (d₀ : d=3^4+1-64) (e₀ : e=3^5+1-224) (f₀ : f=3^6+1-784)
    (p : A+a=0) (q : 2*B+A*a+b=0) (r : 3*C+B*a+A*b+c=0)
    (s : 4*D+C*a+B*b+A*c+d=0)
    (t : 5*E+D*a+C*b+B*c+A*d+e=0)
    (u : 6*F+E*a+D*b+C*c+B*d+A*e+f=0) :
    A=0 ∧ B= -3 ∧ C= -2 ∧ D=0 ∧ E=2 ∧ F=20 := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := powers a b c d e f a₀ b₀ c₀ d₀ e₀ f₀
  simp only [ha,hb,hc,hd,he,hf] at p q r s t u
  omega

end BannerCount