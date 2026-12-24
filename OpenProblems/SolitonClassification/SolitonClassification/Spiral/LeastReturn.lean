import SolitonClassification.Spiral.CentralSection
import SolitonClassification.Ray.TripProfile
import SolitonClassification.PhysicalSupportSmooth

/-! # Position periods are twice the arrival times at the central section -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {x : PeriodicSupportProfile a b 0}

theorem period_curvature (v : Function.Periodic (point u) t) :
    Function.Periodic u.k t := by
  have j : Function.Periodic (profileX u.p u.q (angle u)) t := fun s => congrArg Prod.fst (v s)
  have k : Function.Periodic (profileY u.p u.q (angle u)) t := fun s => congrArg Prod.snd (v s)
  have m : Function.Periodic (fun s => cos (angle u s)) t :=
    Ray.deriv_period (fun s => profileX_hasDerivAt _ _ _ _ s (u.dp s) (u.dq s) (angle_d u s)) j
  have n : Function.Periodic (fun s => sin (angle u s)) t :=
    Ray.deriv_period (fun s => profileY_hasDerivAt _ _ _ _ s (u.dp s) (u.dq s) (angle_d u s)) k
  have r := Ray.deriv_period (fun s => (angle_d u s).cos) m
  have z := Ray.deriv_period (fun s => (angle_d u s).sin) n
  intro s
  have e := r s
  have f := z s
  simp only [m s,n s] at e f
  linear_combination cos (angle u s)*f - sin (angle u s)*e -
    (u.k (s+t)-u.k s)*(cos_sq_add_sin_sq (angle u s))

theorem Pin.period_iff (z : Pin u 0) (t : ℝ) :
    Function.Periodic (point u) (2*t) ↔ Pin u t := by
  constructor
  · intro g
    have p := g (-t)
    have h := z.central t
    have k := period_curvature g (-t)
    have m := (z.symmetry t).1
    rw [show -t+2*t=t by ring] at p k
    rw [mul_zero,zero_sub] at h m
    have y : point u t = 0 := neg_eq_self.mp (h.symm.trans p.symm)
    have w := (origin_iff u t).mp y
    exact ⟨by linarith only [k,m],w.1,w.2⟩
  · intro v s
    rw [show s+2*t=2*t-(2*0-s) by ring,v.central,z.central,neg_neg]

/-- Testing all intermediate pin times suffices. No comparison of
the two tangent directions or count of other self-intersections is needed. -/
theorem Half.primitive_iff (p : Half x t) :
    (∀ r : ℝ, 0 < r → Function.Periodic (point x) r → 2*t ≤ r) ↔
      ∀ s ∈ Ioo (0:ℝ) t, ¬Pin x s := by
  constructor
  · intro v s i h
    exact (not_le.mpr (by linarith only [i.2] : 2*s<2*t))
      (v (2*s) (by linarith only [i.1]) ((p.start.period_iff s).mpr h))
  · intro v r e w
    by_contra! h
    exact v (r/2) ⟨by linarith only [e],by linarith only [h]⟩
      ((p.start.period_iff _).mp (by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]))

end

/-! ## The first positive central return always gives a primitive loop -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {x : PeriodicSupportProfile a b 0}

theorem Pin.isolated (u : PeriodicSupportProfile a b L) (p : Pin u 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ s ∈ Ioo (0:ℝ) d, ¬Pin u s := by
  have e := u.dq 0
  rw [p.inflection,zero_mul,add_zero] at e
  have g : ∀ᶠ s in 𝓝[>] (0:ℝ), slope u.q 0 s ≠ 0 :=
    ((hasDerivAt_iff_tendsto_slope.mp e).mono_left
      (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ h => ne_of_gt h))).eventually_ne one_ne_zero
  obtain ⟨d,h,j⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp g
  refine ⟨d,h,fun s i v => j i ?_⟩
  simp [slope_def_field,p.tangent,v.tangent]

theorem pins_closed (u : PeriodicSupportProfile a b L) :
    IsClosed {s | Pin u s} := by
  have c {f g : ℝ → ℝ} (d : ∀ s, HasDerivAt f (g s) s) :
      IsClosed {s | f s = 0} := isClosed_eq
    (continuous_iff_continuousAt.mpr fun s => (d s).continuousAt) continuous_const
  have e : {s | Pin u s} =
      {s | u.k s = 0} ∩ ({s | u.p s=0} ∩ {s | u.q s=0}) :=
    Set.ext fun s => ⟨fun h => ⟨h.inflection,h.normal,h.tangent⟩,
      fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  rw [e]
  exact (c u.dk).inter ((c u.dp).inter (c u.dq))

theorem Half.first (p : Half x t) :
    ∃ v : ℝ, v ≤ t ∧ Half x v ∧ Function.Periodic (point x) (2*v) ∧
      ∀ r : ℝ, 0 < r → Function.Periodic (point x) r → 2*v ≤ r := by
  obtain ⟨d,w,e⟩ := p.start.isolated _
  have j : d ≤ t := le_of_not_gt fun k => e _ ⟨p.length_pos,k⟩ p.finish
  have c := (isCompact_Icc (a:=d) (b:=t)).inter_right (pins_closed x)
  obtain ⟨v,⟨⟨a,b⟩,m⟩,u⟩ := c.exists_isMinOn ⟨t,⟨j,le_rfl⟩,p.finish⟩ continuousOn_id
  have h : Half x v := ⟨p.start,m,w.trans_le a⟩
  refine ⟨v,b,h,(p.start.period_iff _).mpr m,h.primitive_iff.mpr ?_⟩
  intro s i k
  rcases lt_or_ge s d with z|z
  · exact e _ ⟨i.1,z⟩ k
  · exact (not_le.mpr i.2) (u (a:=s) ⟨⟨z,i.2.le.trans b⟩,k⟩)

end

/-! ## Reconstruction in the ambient classification of similarity profiles -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {x : PeriodicSupportProfile a b 0}

namespace Half
variable (p : Half x t)

theorem varies : ¬ ∃ k : ℝ, ∀ s, p.curve.k s=k := by
  rintro ⟨k,e⟩
  change ∀ s, x.k s=k at e
  have j := (e 0).symm.trans p.start.inflection
  have d (s : ℝ) : HasDerivAt (fun r => x.q r-r) 0 s := by
    apply ((x.dq s).sub (hasDerivAt_id' s)).congr_deriv
    rw [e,j]
    ring
  have w := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0
  rw [p.start.tangent,p.finish.tangent] at w
  linarith only [w,p.length_pos]

theorem top : ∃ s, ∀ r, Radius.stress p.curve r ≤ Radius.stress p.curve s := by
  apply Ray.periodic_max p.curve.period_pos
  · have ck : Continuous p.curve.k := continuous_iff_continuousAt.mpr fun s =>
      (p.curve.dk s).continuousAt
    have cv : Continuous p.curve.v := continuous_iff_continuousAt.mpr fun s =>
      (p.curve.dv s).continuousAt
    unfold Radius.stress
    fun_prop
  · intro s
    unfold Radius.stress
    rw [p.curve.periodic_k s,p.curve.periodic_v s]

variable (e : a^2+b^2=1 ∨ a=1)

def shape : Profile where
  c := p.curve
  a := a
  b := b
  o := p.top.choose
  law := p.law
  normalized := e
  varies := p.varies
  peak := p.top.choose_spec

theorem rotation : (p.shape e).rotation = 0 := p.turning

theorem project (s : ℝ) :
    ((p.shape e).X s).re = (point x s).1 ∧ ((p.shape e).X s).im = (point x s).2 := by
  change Complex.re ((p.curve.x s:ℂ)+p.curve.y s*Complex.I) = p.curve.x s ∧
    Complex.im ((p.curve.x s:ℂ)+p.curve.y s*Complex.I) = p.curve.y s
  simp

theorem smooth : ContDiff ℝ ∞ (p.shape e).X := by
  obtain ⟨k,_,u,v⟩ := IntrinsicRecognition.coordinates_smooth x
  have j : ContDiff ℝ ∞ (angle x) := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun t => (angle_d x t).differentiableAt,?_⟩
    rwa [show deriv (angle x) = x.k from funext fun t => (angle_d x t).deriv]
  change ContDiff ℝ ∞ (fun s =>
    (↑(profileX x.p x.q (angle x) s):ℂ)+ ↑(profileY x.p x.q (angle x) s)*Complex.I)
  have u₁ : ContDiff ℝ ∞ (profileX x.p x.q (angle x)) := by unfold profileX; fun_prop
  have u₂ : ContDiff ℝ ∞ (profileY x.p x.q (angle x)) := by unfold profileY; fun_prop
  exact (Complex.ofRealCLM.contDiff.comp u₁).add
    ((Complex.ofRealCLM.contDiff.comp u₂).mul contDiff_const)

theorem period (r : ℝ) :
    Function.Periodic (p.shape e).X (2*r) ↔ Pin x r := by
  rw [← p.start.period_iff]
  constructor
  · intro h s
    ext
    · rw [← (p.project e _).1,← (p.project e _).1,h s]
    · rw [← (p.project e _).2,← (p.project e _).2,h s]
  · intro h s
    apply Complex.ext
    · rw [(p.project e _).1,(p.project e _).1,h s]
    · rw [(p.project e _).2,(p.project e _).2,h s]

theorem central (s : ℝ) : (p.shape e).X (-s) = -(p.shape e).X s := by
  have h : point x (-s) = -point x s := p.centered s
  apply Complex.ext
  · rw [Complex.neg_re,(p.project e _).1,(p.project e _).1,h]; rfl
  · rw [Complex.neg_im,(p.project e _).2,(p.project e _).2,h]; rfl

end Half

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.period_curvature
#print axioms ClosedSimilarity.Limits.Spiral.Pin.period_iff
#print axioms ClosedSimilarity.Limits.Spiral.Half.primitive_iff
#print axioms ClosedSimilarity.Limits.Spiral.Pin.isolated
#print axioms ClosedSimilarity.Limits.Spiral.pins_closed
#print axioms ClosedSimilarity.Limits.Spiral.Half.first
#print axioms ClosedSimilarity.Limits.Spiral.Half.shape
#print axioms ClosedSimilarity.Limits.Spiral.Half.smooth
#print axioms ClosedSimilarity.Limits.Spiral.Half.period
#print axioms ClosedSimilarity.Limits.Spiral.Half.rotation
#print axioms ClosedSimilarity.Limits.Spiral.Half.central
