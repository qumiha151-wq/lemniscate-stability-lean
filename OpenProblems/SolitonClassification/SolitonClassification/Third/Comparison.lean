import SolitonClassification.Minimum.Theorem
import SolitonClassification.ImageRigidity.Theorem
import SolitonClassification.Moduli.Theorem

/-! # Circle competitors, quartic form and period separation -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Third

/-- Change the marked period while preserving every arclength jet. -/
def traverse (C : ClosedUnitFrenetCurve) (n : ℕ) (h : 0<n) : ClosedUnitFrenetCurve :=
  { C with
    period := (n:ℝ)*C.period
    period_pos := mul_pos (by exact_mod_cast h) C.period_pos
    periodic_x := by simpa only [nsmul_eq_mul] using C.periodic_x.nsmul n
    periodic_y := by simpa only [nsmul_eq_mul] using C.periodic_y.nsmul n
    periodic_tx := by simpa only [nsmul_eq_mul] using C.periodic_tx.nsmul n
    periodic_ty := by simpa only [nsmul_eq_mul] using C.periodic_ty.nsmul n
    periodic_k := by simpa only [nsmul_eq_mul] using C.periodic_k.nsmul n
    periodic_v := by simpa only [nsmul_eq_mul] using C.periodic_v.nsmul n }

theorem circle_levels (n : ℕ) (h : 0<n) :
    ∃ C : ClosedUnitFrenetCurve, ShapeMoments.Images.SelfSimilar C ∧
      Preparation.bendingAction C=4*(n:ℝ)^2*Real.pi^2 := by
  refine ⟨traverse Minimum.unitCircle n h,?_,?_⟩
  · apply (ShapeMoments.Images.three_criteria _).2.2.mp
    exact ⟨1/2,0,0,0,Minimum.circle_law 0⟩
  · simp only [Preparation.bendingAction,traverse,Minimum.unitCircle,one_pow,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,Turning.tau]
    ring

theorem twice : ∃ C : ClosedUnitFrenetCurve, ShapeMoments.Images.SelfSimilar C ∧
    Preparation.bendingAction C=16*Real.pi^2 := by
  have h := circle_levels 2 (by decide)
  norm_num at h
  exact h

end ClosedSimilarity.Third

namespace ClosedSimilarity.Third

open Real BernoulliGeometry

theorem bernoulli_form {m : ℝ} (e : m^2=2) (u : ℝ) :
    ImageRigidity.form (m*(beta u).re,m*(beta u).im)=0 := by
  obtain ⟨a,b⟩ := Minimum.direction_squares u
  simp only [ImageRigidity.form,beta,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero,mul_pow,e]
  linear_combination
    4*height u^4*((phase u).re^2+(phase u).im^2+1)*a - 4*height u^2*b

theorem centered_coordinates {C : ClosedUnitFrenetCurve} {s t d r : ℝ} {R z : ℂ}
    (w : ‖R‖=1) (e : position C t=position C s+(d:ℂ)*R*z) :
    ((C.x t-C.x s)/r,(C.y t-C.y s)/r)=
      HillReturn.Curve.rotate R.arg (d/r*z.re,d/r*z.im) := by
  have a : cos R.arg=R.re := by simpa [w] using Complex.norm_mul_cos_arg R
  have b : sin R.arg=R.im := by simpa [w] using Complex.norm_mul_sin_arg R
  have X := congrArg Complex.re e
  have Y := congrArg Complex.im e
  simp [position,Complex.mul_re,Complex.mul_im] at X Y
  rw [X,Y,HillReturn.Curve.rotate,a,b]
  apply Prod.ext <;> dsimp only <;> ring

/-- The clock model and the quartic image equation agree after one
fixed rotation and the scale change from dilation one. -/
theorem standard_form {C : ClosedUnitFrenetCurve} {x y r : ℝ}
    (rp : 0<r) (r4 : r^4=15/8) (h : Endpoint.Once C 1 x y) :
    ∃ a : ℝ,∀ t : ℝ,ImageRigidity.form
      (HillReturn.Curve.rotate a ((C.x t-x)/r,(C.y t-y)/r))=0 := by
  obtain ⟨s,d,R,p,w,k,hx,hy,_,e⟩ := h
  have q : d^2=2*r^2 := by
    apply (sq_eq_sq₀ (sq_nonneg _) (by positivity)).mp
    linear_combination k-4*r4
  have l : (d/r)^2=2 := by
    rw [div_pow,q,mul_div_cancel_right₀ _ (pow_ne_zero 2 rp.ne')]
  refine ⟨-R.arg,fun t => ?_⟩
  obtain ⟨u,j⟩ := arc_surjective ((t-s)/d)
  have i : s+d*arc u=t := by rw [j,mul_div_cancel₀ _ p.ne'];ring
  have v := e u
  rw [i] at v
  rw [←hx,←hy,centered_coordinates (r:=r) w v,ImageRigidity.rotated_back]
  exact bernoulli_form l u

end ClosedSimilarity.Third

namespace ClosedSimilarity.Third

open HillReturn HillReturn.Curve Real

variable {f g : HillReturn.Curve} {a d T : ℝ}

/-- Local separation of periods follows by projecting on the tangent at T. -/
theorem period_isolated (hf : f.Profile 0) (p : Function.Periodic f.position T) :
    ∀ᶠ S in 𝓝 T, Function.Periodic f.position S → S=T := by
  let project (x : ℝ × ℝ) := f.A T*x.1 + f.B T*x.2
  have j : HasDerivAt (fun s => project (f.position s)) 1 T := by
    apply (((hf.dx T).const_mul (f.A T)).add ((hf.dy T).const_mul (f.B T))).congr_deriv
    nlinarith [hf.unit T]
  have h := j.eventually_ne (c:=project (f.position T)) (show (1:ℝ) ≠ 0 from one_ne_zero)
  filter_upwards [eventually_nhdsWithin_iff.mp h] with S e q
  by_contra n
  have k : f.position S=f.position T := by
    simpa only [zero_add] using (q 0).trans (p 0).symm
  exact e n (congrArg project k)

/-- The tangent and its derivative transform by the same rotation.
Their oriented determinant recovers the signed curvature. -/
theorem curvature_rotated (hf : f.Profile 0) (hg : g.Profile 0)
    (e : ∀ s, f.position s=rotate a (g.position (s+d))) :
    ∀ s, f.k s=g.k (s+d) := by
  have x : f.x = fun s => cos a*g.x (s+d)-sin a*g.y (s+d) :=
    funext fun s => congrArg Prod.fst (e s)
  have y : f.y = fun s => sin a*g.x (s+d)+cos a*g.y (s+d) :=
    funext fun s => congrArg Prod.snd (e s)
  have A (s : ℝ) : f.A s=cos a*g.A (s+d)-sin a*g.B (s+d) := by
    have h := hf.dx s
    rw [x] at h
    exact h.unique ((((hg.dx (s+d)).comp_add_const s d).const_mul (cos a)).sub
      (((hg.dy (s+d)).comp_add_const s d).const_mul (sin a)))
  have B (s : ℝ) : f.B s=sin a*g.A (s+d)+cos a*g.B (s+d) := by
    have h := hf.dy s
    rw [y] at h
    exact h.unique ((((hg.dx (s+d)).comp_add_const s d).const_mul (sin a)).add
      (((hg.dy (s+d)).comp_add_const s d).const_mul (cos a)))
  intro s
  have dA := (hg.dA (s+d)).comp_add_const s d
  have dB := (hg.dB (s+d)).comp_add_const s d
  have m : -f.k s*f.B s= -g.k (s+d)*f.B s := by
    have h := hf.dA s
    rw [funext A] at h
    exact (h.unique ((dA.const_mul (cos a)).sub (dB.const_mul (sin a)))).trans (by
      rw [B s];ring)
  have n : f.k s*f.A s=g.k (s+d)*f.A s := by
    have h := hf.dB s
    rw [funext B] at h
    exact (h.unique ((dA.const_mul (sin a)).add (dB.const_mul (cos a)))).trans (by
      rw [A s];ring)
  linear_combination f.A s * n - f.B s * m - (f.k s-g.k (s+d)) * hf.unit s

/-- In the common normalization, Bernoulli profiles have exactly the same
periods, and a translation of arclength identifies their curvatures. -/
theorem bernoulli_match (hf : f.Profile 0) (hg : g.Profile 0)
    (bf : f.bernoulli) (bg : g.bernoulli) :
    ∃ d : ℝ, (∀ T, Function.Periodic f.position T ↔ Function.Periodic g.position T) ∧
      ∀ s, f.k s=g.k (d+s) := by
  obtain ⟨u,a,h⟩ := bf
  obtain ⟨v,b,k⟩ := bg
  let d := v-u
  have e (s : ℝ) : f.position s=rotate (a-b) (g.position (s+d)) := by
    have i := h (s-u)
    have j := k (s-u)
    rw [add_sub_cancel] at i
    rw [show v+(s-u)=s+d by unfold d;ring] at j
    rw [i,j,← rotate_sum,sub_add_cancel]
  have back (s : ℝ) : g.position s=rotate (-(a-b)) (f.position (s-d)) := by
    rw [e,sub_add_cancel,ImageRigidity.rotated_back]
  refine ⟨d,fun T => ?_,fun s => ?_⟩
  · constructor
    · intro w s
      rw [back,back,show s+T-d=s-d+T by ring,w (s-d)]
    · intro w s
      rw [e,e,add_right_comm s T d,w (s+d)]
  · rw [add_comm d s]
    exact curvature_rotated hf hg e s

end ClosedSimilarity.Third

#print axioms ClosedSimilarity.Third.circle_levels
#print axioms ClosedSimilarity.Third.twice
#print axioms ClosedSimilarity.Third.bernoulli_form
#print axioms ClosedSimilarity.Third.centered_coordinates
#print axioms ClosedSimilarity.Third.standard_form
#print axioms ClosedSimilarity.Third.period_isolated
#print axioms ClosedSimilarity.Third.curvature_rotated
#print axioms ClosedSimilarity.Third.bernoulli_match
