import LengthGrowth.ActualFlow.PhaseSplit

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Frame

/-- Spatial data on a quarter arc. The fields p, r, j, b are the first
through fourth arclength derivatives of the signed curvature. -/
structure Arc where
  l : ℝ
  hl : 0 ≤ l
  k : ℝ → ℝ
  p : ℝ → ℝ
  r : ℝ → ℝ
  j : ℝ → ℝ
  b : ℝ → ℝ
  G : ℝ → ℝ
  θ : ℝ → ℝ
  x : ℝ → ℝ
  y : ℝ → ℝ
  dk : ∀ s ∈ Icc 0 l, HasDerivAt k (p s) s
  dp : ∀ s ∈ Icc 0 l, HasDerivAt p (r s) s
  dr : ∀ s ∈ Icc 0 l, HasDerivAt r (j s) s
  dj : ∀ s ∈ Icc 0 l, HasDerivAt j (b s) s
  dG : ∀ s ∈ Icc 0 l, HasDerivAt G (1/2-k s*(r s+k s^3/2)) s
  dθ : ∀ s ∈ Icc 0 l, HasDerivAt θ (k s) s
  dx : ∀ s ∈ Icc 0 l, HasDerivAt x (Real.cos (θ s)) s
  dy : ∀ s ∈ Icc 0 l, HasDerivAt y (Real.sin (θ s)) s
  k0 : k 0 = 0
  r0 : r 0 = 0
  G0 : G 0 = 0
  x0 : x 0 = 0
  y0 : y 0 = 0
  pl : p l = 0
  jl : j l = 0

theorem constant_on {f : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (df : ∀ s ∈ Icc 0 l, HasDerivAt f 0 s) : f l = f 0 := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := f) (f' := fun _ => (0:ℝ)) hl
    (fun s hs => (df s hs).continuousAt.continuousWithinAt)
    (fun s hs => df s (Ioo_subset_Icc_self hs)) (continuous_const.intervalIntegrable ..)
  apply sub_eq_zero.mp
  simpa using e.symm

theorem same_primitive {f g h : ℝ → ℝ} {l : ℝ} (start : f 0 = g 0)
    (df : ∀ s ∈ Icc 0 l, HasDerivAt f (h s) s)
    (dg : ∀ s ∈ Icc 0 l, HasDerivAt g (h s) s)
    {s : ℝ} (hs : s ∈ Icc 0 l) : f s = g s := by
  have e := constant_on (f := fun r => f r-g r) hs.1 (fun r hr => by
    have hrl : r ∈ Icc 0 l := ⟨hr.1, hr.2.trans hs.2⟩
    exact ((df r hrl).sub (dg r hrl)).congr_deriv (sub_self _))
  simpa [start,sub_eq_zero] using e

namespace Arc

variable (a : Arc)

def F (s : ℝ) := a.r s + a.k s^3/2
def Fs (s : ℝ) := a.j s + 3/2*a.k s^2*a.p s
def angleRate (s : ℝ) := -a.Fs s + a.k s*a.G s
def rateX (s : ℝ) := a.F s*Real.sin (a.θ s)+a.G s*Real.cos (a.θ s)-a.x s/2
def rateY (s : ℝ) := -a.F s*Real.cos (a.θ s)+a.G s*Real.sin (a.θ s)-a.y s/2
def curvatureRate (s : ℝ) :=
  -a.b s-5/2*a.k s^2*a.r s-3*a.k s*a.p s^2-a.k s^5/2+a.k s/2+a.G s*a.p s

theorem force_deriv {s : ℝ} (hs : s ∈ Icc 0 a.l) : HasDerivAt a.F (a.Fs s) s := by
  apply ((a.dr s hs).add (((a.dk s hs).pow 3).div_const 2)).congr_deriv
  unfold Fs
  ring

/-- The prescribed scalar evolution is the spatial derivative of the
reconstructed angular velocity. -/
theorem angle_deriv {s : ℝ} (hs : s ∈ Icc 0 a.l) :
    HasDerivAt a.angleRate (a.curvatureRate s) s := by
  have h := (a.dj s hs).add ((((a.dk s hs).pow 2).const_mul (3/2)).mul (a.dp s hs))
  apply (h.neg.add ((a.dk s hs).mul (a.dG s hs))).congr_deriv
  unfold curvatureRate
  simp only [Pi.pow_apply]
  ring

theorem rateX_deriv {s : ℝ} (hs : s ∈ Icc 0 a.l) :
    HasDerivAt a.rateX (-Real.sin (a.θ s)*a.angleRate s) s := by
  apply ((((a.force_deriv hs).mul (a.dθ s hs).sin).add
    ((a.dG s hs).mul (a.dθ s hs).cos)).sub ((a.dx s hs).div_const 2)).congr_deriv
  unfold angleRate F
  ring

theorem rateY_deriv {s : ℝ} (hs : s ∈ Icc 0 a.l) :
    HasDerivAt a.rateY (Real.cos (a.θ s)*a.angleRate s) s := by
  apply ((((a.force_deriv hs).neg.mul (a.dθ s hs).cos).add
    ((a.dG s hs).mul (a.dθ s hs).sin)).sub ((a.dy s hs).div_const 2)).congr_deriv
  simp only [Pi.neg_apply]
  unfold angleRate F
  ring

/-- Time variations at fixed arclength. The three derivative hypotheses are
obtained by differentiating θ_s=k, x_s=cos θ and y_s=sin θ in time. -/
structure Variation where
  α : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  dα : ∀ s ∈ Icc 0 a.l, HasDerivAt α (a.curvatureRate s) s
  du : ∀ s ∈ Icc 0 a.l, HasDerivAt u (-Real.sin (a.θ s)*α s) s
  dv : ∀ s ∈ Icc 0 a.l, HasDerivAt v (Real.cos (a.θ s)*α s) s
  α0 : α 0 = -a.j 0
  u0 : u 0 = 0
  v0 : v 0 = 0

theorem reconstruct (w : a.Variation) {s : ℝ} (hs : s ∈ Icc 0 a.l) :
    w.α s = a.angleRate s ∧ w.u s = a.rateX s ∧ w.v s = a.rateY s := by
  have eqα (z : ℝ) (hz : z ∈ Icc 0 a.l) : w.α z = a.angleRate z :=
    same_primitive (by simp [angleRate, Fs, w.α0, a.k0]) w.dα (fun _ h => a.angle_deriv h) hz
  refine ⟨eqα s hs, ?_, ?_⟩
  · apply same_primitive (by simp [rateX,F,w.u0,a.k0,a.r0,a.G0,a.x0]) w.du _ hs
    intro z hz
    rw [eqα z hz]
    exact a.rateX_deriv hz
  · apply same_primitive (by simp [rateY,F,w.v0,a.k0,a.r0,a.G0,a.y0]) w.dv _ hs
    intro z hz
    rw [eqα z hz]
    exact a.rateY_deriv hz

end Arc

/-- A space-time differential in the coordinates (time, arclength). -/
def PartialData (f : ℝ × ℝ → ℝ) (t s ft fs : ℝ) : Prop :=
  ∃ D : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt f D (t,s) ∧ D (1,0) = ft ∧ D (0,1) = fs

theorem moving_trace {f : ℝ × ℝ → ℝ} {t ft fs v : ℝ} {l : ℝ → ℝ}
    (df : PartialData f t (l t) ft fs) (dl : HasDerivAt l v t) :
    HasDerivAt (fun z => f (z,l z)) (ft+v*fs) t := by
  obtain ⟨D,hD,ht,hs⟩ := df
  have h := HasFDerivAt.comp_hasDerivAt t (l := f) hD ((hasDerivAt_id' t).prodMk dl)
  apply h.congr_deriv
  have e : ((1,v) : ℝ × ℝ) = (1,0) + v • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  rw [e,map_add,map_smul,ht,hs,smul_eq_mul]

/-- The quarter arc and its fixed-arclength variations along the evolution.
Only the endpoint differentials need to be supplied in space-time form. -/
structure Evolution where
  arc : ℝ → Arc
  w : ∀ t, (arc t).Variation
  dl : ∀ t, 0 ≤ t → HasDerivAt (fun z => (arc z).l) (-(arc t).G (arc t).l) t
  dθ : ∀ t, 0 ≤ t → PartialData (fun z => (arc z.1).θ z.2) t (arc t).l
    ((w t).α (arc t).l) ((arc t).k (arc t).l)
  dx : ∀ t, 0 ≤ t → PartialData (fun z => (arc z.1).x z.2) t (arc t).l
    ((w t).u (arc t).l) (Real.cos ((arc t).θ (arc t).l))
  dy : ∀ t, 0 ≤ t → PartialData (fun z => (arc z.1).y z.2) t (arc t).l
    ((w t).v (arc t).l) (Real.sin ((arc t).θ (arc t).l))

namespace Evolution

variable (e : Evolution)

def angle (t : ℝ) := (e.arc t).θ (e.arc t).l
def X (t : ℝ) := (e.arc t).x (e.arc t).l
def Y (t : ℝ) := (e.arc t).y (e.arc t).l
def Q (t : ℝ) := e.X t*Real.cos (e.angle t) + e.Y t*Real.sin (e.angle t)

theorem trace_laws {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt e.angle 0 t ∧
    HasDerivAt e.X ((e.arc t).F (e.arc t).l * Real.sin (e.angle t)-e.X t/2) t ∧
    HasDerivAt e.Y (-(e.arc t).F (e.arc t).l * Real.cos (e.angle t)-e.Y t/2) t := by
  obtain ⟨hθ,hx,hy⟩ := (e.arc t).reconstruct (e.w t)
     (s := (e.arc t).l) ⟨(e.arc t).hl, le_rfl⟩
  refine ⟨(moving_trace (e.dθ t ht) (e.dl t ht)).congr_deriv ?_,
    (moving_trace (e.dx t ht) (e.dl t ht)).congr_deriv ?_,
    (moving_trace (e.dy t ht) (e.dl t ht)).congr_deriv ?_⟩
  · rw [hθ]
    simp only [Arc.angleRate, Arc.Fs, (e.arc t).pl, (e.arc t).jl]
    ring
  · rw [hx]
    unfold Arc.rateX X angle
    ring
  · rw [hy]
    unfold Arc.rateY Y angle
    ring

theorem axis_fixed {t : ℝ} (ht : 0 ≤ t) : e.angle t = e.angle 0 :=
  constant_on ht (fun _ h => (e.trace_laws h.1).1)

theorem projection_law {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt e.Q (-e.Q t/2) t := by
  obtain ⟨hθ,hx,hy⟩ := e.trace_laws ht
  apply ((hx.mul hθ.cos).add (hy.mul hθ.sin)).congr_deriv
  unfold Q
  ring

end Evolution

/-- In physical time the dilation cancels in the normal component.
The normalized tangential velocity G can include any change of parameter. -/
theorem physical_velocity {r τ x y : ℝ → ℝ} {t θ F G ν : ℝ}
    (hr : HasDerivAt r (r t * ν/2) t)
    (hc : HasDerivAt τ ν t) (scale : r t ^ 4 * ν = 1)
    (hx : HasDerivAt x (F*Real.sin θ+G*Real.cos θ-x (τ t)/2) (τ t))
    (hy : HasDerivAt y (-F*Real.cos θ+G*Real.sin θ-y (τ t)/2) (τ t)) :
    ∃ vx vy : ℝ, HasDerivAt (fun z => r z*x (τ z)) vx t ∧
      HasDerivAt (fun z => r z*y (τ z)) vy t ∧
      r t ^ 3 * (-Real.sin θ*vx+Real.cos θ*vy) = -F := by
  refine ⟨_, _, hr.mul (hx.comp t hc), hr.mul (hy.comp t hc), ?_⟩
  linear_combination -F * (r t)^4 * ν * Real.sin_sq_add_cos_sq θ - F * scale

end LengthGrowth.RotatingFront.Frame
#print axioms LengthGrowth.RotatingFront.Frame.Arc.reconstruct
#print axioms LengthGrowth.RotatingFront.Frame.Evolution.axis_fixed
#print axioms LengthGrowth.RotatingFront.Frame.Evolution.projection_law
#print axioms LengthGrowth.RotatingFront.Frame.physical_velocity
