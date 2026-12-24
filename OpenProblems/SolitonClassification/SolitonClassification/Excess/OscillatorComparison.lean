import SolitonClassification.Excess.PeakResiduals

/-! # A direct two-scale comparison by adjoint sine and cosine fields -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

theorem norm_barrier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {B : ℝ → ℝ} (z : ‖f a‖ ≤ B a)
    (g : ∀ t ∈ Icc a b, ∃ u v, HasDerivAt f u t ∧ HasDerivAt B v t ∧ ‖u‖ ≤ v)
    (h : x ∈ Icc a b) : ‖f x‖ ≤ B x := by
  have k (t) (i : t ∈ Icc a b) :
      HasDerivAt f (deriv f t) t ∧ HasDerivAt B (deriv B t) t ∧ ‖deriv f t‖≤deriv B t := by
    obtain ⟨u,v,p,q,r⟩ := g t i
    rw [p.deriv,q.deriv]
    exact ⟨p,q,r⟩
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f' := deriv f)
    (B' := deriv B) (fun t i => (k t i).1.continuousAt.continuousWithinAt)
    (fun t i => (k t (Ico_subset_Icc_self i)).1.hasDerivWithinAt) z
    (fun t i => (k t i).2.1.continuousAt.continuousWithinAt)
    (fun t i => (k t (Ico_subset_Icc_self i)).2.1.hasDerivWithinAt)
    (fun t i => (k t (Ico_subset_Icc_self i)).2.2) h

theorem sin_quotient {n : ℕ} (l : n=1 ∨ n=2) (h : 0<cos t) :
    ∃ u, HasDerivAt (fun s => sin s/cos s^n) u t ∧ 1/cos t^(n+1)≤u := by
  rcases l with rfl|rfl
  · simp only [pow_one,show 1+1=2 by decide]
    exact ⟨_,by simpa only [←Real.tan_eq_sin_div_cos] using Real.hasDerivAt_tan h.ne',le_rfl⟩
  · refine ⟨(1+sin t^2)/cos t^3,?_,div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)⟩
    apply ((Real.hasDerivAt_sin t).div ((Real.hasDerivAt_cos t).pow 2)
      (pow_ne_zero _ h.ne')).congr_deriv
    rw [←Real.sin_sq_add_cos_sq t]
    norm_num
    field_simp
    linarith only [Real.sin_sq_add_cos_sq t]

theorem quarter_bound (h : x<π/2) : x≤2 :=
  by linarith only [h,Real.pi_lt_four]

theorem quarter_sin (u : 0≤x) (v : x<π/2) : 0≤sin x :=
  Real.sin_nonneg_of_nonneg_of_le_pi u (by linarith only [v,pi_pos])

theorem integrate_secant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n : ℕ} (l : n=1 ∨ n=2)
    (v : X<π/2) (u : 0≤b) (z : ‖f 0‖≤R)
    (g : ∀ t ∈ Icc 0 X, ∃ w, HasDerivAt f w t ∧ ‖w‖≤a+b/cos t^(n+1))
    (h : x ∈ Icc 0 X) : ‖f x‖≤R+a*x+b/cos x^n := by
  let B := fun t => R+a*t+b*(sin t/cos t^n)
  have s : ‖f x‖≤B x := by
    refine norm_barrier (a := 0) (b := X) (by simpa [B] using z) ?_ h
    intro t i
    obtain ⟨w,dw,j⟩ := g t i
    obtain ⟨r,dr,k⟩ := sin_quotient l (cos_plus i.1 (i.2.trans_lt v))
    refine ⟨_,_,dw,((hasDerivAt_const_mul a).const_add R).add (dr.const_mul b),j.trans ?_⟩
    rw [div_eq_mul_one_div b]
    exact add_le_add_right (mul_le_mul_of_nonneg_left k u) _
  have e := cos_plus h.1 (h.2.trans_lt v)
  refine s.trans (add_le_add le_rfl ?_)
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right u (Real.sin_le_one _)) (by positivity)

end

/-! ## One projection of the adjoint oscillator controls the velocity -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {F G U V m n L : ℝ → ℂ}

theorem test_bound (x : ℝ) {p q : ℂ} (i : ‖p‖≤a) (j : ‖q‖≤a) :
    ‖(sin x:ℂ)*p+(cos x:ℂ)*q‖≤2*a := by
  have u : ‖(sin x:ℂ)‖≤1 := by rw [Complex.norm_real,Real.norm_eq_abs];exact abs_sin_le_one _
  have v : ‖(cos x:ℂ)‖≤1 := by rw [Complex.norm_real,Real.norm_eq_abs];exact abs_cos_le_one _
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) u).trans i)
    ((mul_le_of_le_one_left (norm_nonneg _) v).trans j)

def testField (F G : ℝ → ℂ) (x t : ℝ) :=
  (sin (t-x):ℂ)*F t+(cos (t-x):ℂ)*G t

theorem test_rate {u v : ℂ} (i : HasDerivAt F u t) (j : HasDerivAt G v t) (x : ℝ) :
    HasDerivAt (testField F G x)
      ((sin (t-x):ℂ)*(u-G t)+(cos (t-x):ℂ)*(v+F t)) t := by
  have h := (hasDerivAt_id' t).sub_const x
  apply ((h.sin.ofReal_comp.mul i).add (h.cos.ofReal_comp.mul j)).congr_deriv
  simp only [mul_one,Complex.ofReal_neg]
  ring

/-- A comparison retaining the length of the interval for small x. -/
theorem second_component (v : X<π/2) (u : 0≤b) (i : ‖F 0‖≤R) (j : ‖G 0‖≤R)
    (g : ∀ t ∈ Icc 0 X, ∃ w y, HasDerivAt F w t ∧ HasDerivAt G y t ∧
      ‖w-G t‖≤a+b/cos t^3 ∧ ‖y+F t‖≤a+b/cos t^3)
    (h : x ∈ Icc 0 X) : ‖G x‖≤2*R+2*a*x+2*b/cos x^2 := by
  have z : ‖testField F G x 0‖≤2*R := test_bound _ i j
  have k : testField F G x x = G x := by simp [testField]
  rw [←k]
  refine integrate_secant (Or.inr rfl) v (by positivity) z ?_ h
  intro t l
  obtain ⟨w,y,p,q,s,r⟩ := g t l
  refine ⟨_,test_rate p q x,(test_bound _ s r).trans ?_⟩
  apply le_of_eq
  ring

end

/-! ## Compare a corrected trajectory to an arbitrary forced trial curve -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {F G U V m n L : ℝ → ℂ}

structure Trial (d : Dial) (a X : ℝ) (m n : ℝ → ℂ) : Prop where
  nn : 0≤a
  start : m 0=d.U 0
  speed : n 0=1
  dm : ∀ t ∈ Icc 0 X, HasDerivAt m (n t) t
  dn : ∀ t ∈ Icc 0 X, ∃ w, HasDerivAt n w t ∧ ‖d.force t-d.U t+(w+m t)‖≤a

theorem cos_decrease (u : 0≤x) (v : x<π/2) (w : 0≤b) {i j : ℕ} (ij : i≤j) :
    b/cos x^i ≤ b/cos x^j :=
  div_le_div_of_nonneg_left w (pow_pos (cos_plus u v) _)
    (pow_le_pow_of_le_one (cos_plus u v).le (cos_le_one _) ij)

theorem no_cos (u : 0≤x) (v : x<π/2) (w : 0≤b) (n : ℕ) :
    b≤b/cos x^n := by simpa using cos_decrease u v w (Nat.zero_le n)

theorem Approx.second (f : Approx d M X U V) (g : Trial d a X m n)
    (w : 0≤M) (v : X<π/2) (i : x ∈ Icc 0 X) :
    ‖V x-n x‖ ≤ 2*(M*beat d)+2*a*x+2*(2*(M*beat d))/cos x^2 := by
  have u := mul_nonneg w (beat_pos d).le
  have o : (0:ℝ) ∈ Icc 0 X := ⟨le_rfl,i.1.trans i.2⟩
  have l : ‖U 0-m 0‖≤M*beat d := by simpa [g.start] using f.pointU 0 o
  have k : ‖V 0-n 0‖≤M*beat d := by simpa [g.speed] using f.pointV 0 o
  refine second_component (F:=fun t => U t-m t) (G:=fun t => V t-n t)
    v (by positivity) l k ?_ i
  intro t j
  obtain ⟨y,h₁,p⟩ := f.rateU t j
  obtain ⟨r,h₂,q⟩ := f.rateV t j
  obtain ⟨s,h₃,e⟩ := g.dn t j
  have k := cos_decrease j.1 (j.2.trans_lt v) u (by decide : 2≤3)
  have k' := cos_decrease j.1 (j.2.trans_lt v) u (by decide : 1≤3)
  rw [pow_one] at k'
  have J (a b c : ℂ) : ‖a-b-c‖≤‖a‖+‖b‖+‖c‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  refine ⟨_,_,h₁.sub (g.dm t j),h₂.sub h₃,?_,?_⟩
  · rw [show y-n t-(V t-n t)=(y-d.V t)-(V t-d.V t) by abel]
    refine (norm_sub_le _ _).trans ?_
    rw [mul_div_assoc 2]
    linarith only [p,k,f.pointV t j,g.nn]
  · rw [show r-s+(U t-m t)=(r+d.force t)-(-(U t-d.U t))-
        (d.force t-d.U t+(s+m t)) by abel]
    refine (J _ _ _).trans ?_
    rw [norm_neg]
    rw [mul_div_assoc 2]
    linarith only [q,e,k',f.pointU t j]

end

/-! ## Uniform comparison for both fields with optimal endpoint powers -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {F G U V m n L : ℝ → ℂ}

theorem norm_via {E : Type*} [SeminormedAddCommGroup E] {P Q Z : E}
    (p : ‖Z-P‖≤a) (q : ‖Z-Q‖≤b) : ‖P-Q‖≤a+b := by
  rw [←norm_sub_rev P Z] at p
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add p q)

theorem Approx.velocity (f : Approx d M X U V) (g : Trial d a X m n)
    (w : 0≤M) (v : X<π/2) (i : x ∈ Icc 0 X) :
    ‖d.V x-n x‖ ≤ 2*a*x+7*(M*beat d/cos x^2) := by
  have q := no_cos i.1 (i.2.trans_lt v) (mul_nonneg w (beat_pos d).le) 2
  refine (norm_via (f.pointV x i) (f.second g w v i)).trans ?_
  rw [mul_div_assoc 2, mul_div_assoc 2]
  linarith only [q]

theorem Approx.position (f : Approx d M X U V) (g : Trial d a X m n)
    (w : 0≤M) (v : X<π/2) (i : x ∈ Icc 0 X) :
    ‖d.U x-m x‖ ≤ 8*a+10*(M*beat d/cos x) := by
  have u := mul_nonneg w (beat_pos d).le
  have o : (0:ℝ) ∈ Icc 0 X := ⟨le_rfl,i.1.trans i.2⟩
  have l : ‖U 0-m 0‖≤M*beat d := by simpa [g.start] using f.pointU 0 o
  have h : ‖U x-m x‖≤M*beat d+4*a*x+8*(M*beat d)/cos x^1 := by
    refine integrate_secant (f:=fun t => U t-m t) (Or.inl rfl) v (by positivity) l ?_ i
    intro t j
    obtain ⟨y,m₁,n₁⟩ := f.rateU t j
    refine ⟨_,m₁.sub (g.dm t j),(norm_sub_le_norm_sub_add_norm_sub y (d.V t) (n t)).trans ?_⟩
    rw [mul_div_assoc 8,show 1+1=2 by decide]
    linarith only [n₁,f.velocity g w v j,
      mul_le_mul_of_nonneg_left (quarter_bound (j.2.trans_lt v)) g.nn]
  have q := no_cos i.1 (i.2.trans_lt v) u 1
  rw [pow_one] at q h
  refine (norm_via (f.pointU x i) h).trans ?_
  rw [mul_div_assoc 8]
  linarith only [q,mul_le_mul_of_nonneg_left (quarter_bound (i.2.trans_lt v)) g.nn]

structure Accuracy (M : ℝ) : Prop where
  large : 1≤M
  compare : ∀ {d : Dial} {X a : ℝ} {m n : ℝ → ℂ},
    Central d X → 0<X → Trial d a X m n → ∀ x ∈ Icc 0 X,
    ‖d.V x-n x‖ ≤ 2*a*x+M*beat d/cos x^2 ∧ ‖d.U x-m x‖ ≤ 8*a+M*beat d/cos x

theorem accuracy : ∃ M, Accuracy M := by
  obtain ⟨C,l,k⟩ := slow_residuals
  refine ⟨10*C,by linarith only [l],?_⟩
  intro d X a m n h v g x i
  obtain ⟨U,V,f⟩ := k h v
  have w : 0≤C := zero_le_one.trans l
  simp only [mul_assoc (10:ℝ),mul_div_assoc (10:ℝ)]
  refine ⟨(f.velocity g w h.small i).trans ?_,f.position g w h.small i⟩
  have u := beat_pos d
  have r : 0 ≤ C*beat d/cos x^2 := by positivity
  linarith only [r]

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.norm_barrier
#print axioms ClosedSimilarity.Limits.Excess.sin_quotient
#print axioms ClosedSimilarity.Limits.Excess.integrate_secant
#print axioms ClosedSimilarity.Limits.Excess.test_rate
#print axioms ClosedSimilarity.Limits.Excess.second_component
#print axioms ClosedSimilarity.Limits.Excess.Approx.second
#print axioms ClosedSimilarity.Limits.Excess.Approx.velocity
#print axioms ClosedSimilarity.Limits.Excess.Approx.position
#print axioms ClosedSimilarity.Limits.Excess.accuracy
