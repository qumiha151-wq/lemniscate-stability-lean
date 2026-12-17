import SolitonClassification.MomentScaleBound

/-! A complementary-interval inequality and the torque of the similarity field. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

variable {L A : ℝ} {f g u v : ℝ → ℝ}

/-- Use complementary intervals of the same period for the two drops. -/
theorem round_trip (hl : 0<L) (p : Function.Periodic f L) (q : Function.Periodic g L)
    (d : ∀ t, HasDerivAt f (u t) t) (e : ∀ t, HasDerivAt g (v t) t)
    (a : ∀ t, -A≤u t) (b : ∀ t, -A≤v t) (s t : ℝ) :
    f s-f t+(g t-g s) ≤ A*L := by
  have r : Function.Periodic (fun x => (f (s+x),g (s+x))) L := by
    intro x
    simp only [←add_assoc,p _,q _]
  obtain ⟨w,hw,h⟩ := r.exists_mem_Ico₀ hl (t-s)
  simp only [add_sub_cancel,Prod.mk.injEq] at h
  obtain ⟨x,_,i⟩ := between_value d s (s+w)
  obtain ⟨y,_,j⟩ := between_value e (s+w) (s+L)
  rw [q s,show s+L-(s+w) = L-w by ring] at j
  rw [add_sub_cancel_left] at i
  rw [h.1,h.2]
  linarith only [i,j,mul_le_mul_of_nonneg_left (a x) hw.1,
    mul_le_mul_of_nonneg_left (b y) (sub_nonneg.mpr hw.2.le)]

def shape (H r : ℝ) := H*r - r*|r|/2

theorem shape_rate (H x : ℝ) : HasDerivAt (shape H) (H-|x|) x := by
  have r : HasDerivAt (fun t : ℝ => t*|t|) (2*|x|) x := by
    rcases lt_trichotomy x 0 with h|h|h
    · have a := (hasDerivAt_id' x).mul (hasDerivAt_id' x).neg
      have b : (fun t : ℝ => t*|t|) =ᶠ[𝓝 x] (fun t => t*(-t)) := by
        filter_upwards [gt_mem_nhds h] with t ht
        rw [abs_of_neg ht]
      exact (a.congr_of_eventuallyEq b).congr_deriv (by simp only [abs_of_neg h,Pi.neg_apply];ring)
    · subst x
      rw [abs_zero,mul_zero]
      rw [hasDerivAt_iff_tendsto_slope]
      have b : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (continuous_abs.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
      apply b.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      have v : t≠0 := ht
      simp [slope_def_field,v]
    · have a := (hasDerivAt_id' x).mul (hasDerivAt_id' x)
      have b : (fun t : ℝ => t*|t|) =ᶠ[𝓝 x] (fun t => t*t) := by
        filter_upwards [lt_mem_nhds h] with t ht
        rw [abs_of_pos ht]
      exact (a.congr_of_eventuallyEq b).congr_deriv (by rw [abs_of_pos h];ring)
  apply (((hasDerivAt_id' x).const_mul H).sub (r.div_const 2)).congr_deriv
  ring

end

section

variable (m : Marked)

def normal (s : ℝ) := (m.across s-m.rot*m.along s)/(1+m.rot^2)
def radial (s : ℝ) := (m.along s+m.rot*m.across s)/(1+m.rot^2)
def radius (s : ℝ) := (normal m s ^ 2 + radial m s ^ 2)/2
def torque (s : ℝ) :=
  m.curve.v s*radial m s-m.curve.k s^2/2*normal m s-m.curve.k s

theorem project (s : ℝ) : normal m s+m.rot*radial m s=m.across s := by
  unfold normal radial
  have n : 0<1+m.rot^2 := by positivity
  field_simp
  ring

theorem normal_period : Function.Periodic (normal m) m.curve.period :=
  fun s => by simp only [normal,m.across_period s,m.along_period s]

theorem radial_period : Function.Periodic (radial m) m.curve.period :=
  fun s => by simp only [radial,m.across_period s,m.along_period s]

theorem radius_period : Function.Periodic (radius m) m.curve.period :=
  fun s => by simp only [radius,normal_period m s,radial_period m s]

theorem torque_period : Function.Periodic (torque m) m.curve.period :=
  fun s => by simp only [torque,m.curve.periodic_k s,m.curve.periodic_v s,normal_period m s,radial_period m s]

variable {m} (h : m.Anchored)
include h

theorem normal_rate (s : ℝ) : HasDerivAt (normal m) (-m.curve.k s*radial m s) s := by
  apply (((m.across_rate s).sub ((m.along_rate s).const_mul _)).div_const _).congr_deriv
  rw [h.scale,radial]
  ring

theorem radial_rate (s : ℝ) : HasDerivAt (radial m) (1+m.curve.k s*normal m s) s := by
  apply (((m.along_rate s).add ((m.across_rate s).const_mul _)).div_const _).congr_deriv
  rw [h.scale,normal]
  have n : 0<1+m.rot^2 := by positivity
  field_simp
  ring

theorem radius_rate (s : ℝ) : HasDerivAt (radius m) (radial m s) s := by
  apply ((((normal_rate h s).pow 2).add ((radial_rate h s).pow 2)).div_const 2).congr_deriv
  ring

theorem torque_rate (s : ℝ) :
    HasDerivAt (torque m) (-m.across s * radial m s) s := by
  apply ((((m.v_rate s).mul (radial_rate h s)).sub
    ((((m.curve.dk s).pow 2).div_const 2).mul (normal_rate h s))).sub (m.curve.dk s)).congr_deriv
  simp only [Pi.pow_apply]
  ring

theorem radius_flat (c : ∀ s, radius m s=radius m 0) : m.FlatBend := by
  have z (s : ℝ) : radial m s=0 :=
    (radius_rate h s).unique (by rw [show radius m = fun _ => radius m 0 from funext c]; exact hasDerivAt_const s _)
  have t (s : ℝ) : 1+m.curve.k s*normal m s=0 :=
    (radial_rate h s).unique (by rw [show radial m = fun _ => 0 from funext z]; exact hasDerivAt_const s _)
  have b (s : ℝ) : normal m s=normal m 0 := by
    have r := diff_control (normal_rate h) (K:=0) (fun x => by simp [z x]) 0 s
    simpa [sub_eq_zero] using r
  intro s
  have p : normal m 0≠0 := by intro a; have u:=t 0; rw [a] at u; norm_num at u
  apply mul_right_cancel₀ p
  have u := t s
  rw [b s] at u
  linarith only [u,t 0]

end

section

variable {m : Marked} {r K H z b y q : ℝ}

theorem wedge (a : |z|≤H) (c : |y|≤K) (e : |b|=|m.rot|) :
    -(K^2*H^2/4) ≤ (-m.rot)*(-m.rot*q^2-y*z*q) +
      (b*K)*((H-|z|)*q) := by
  have v := (abs_nonneg y).trans c
  have s : |m.rot*y*z*q| ≤ |m.rot| *K*|z| *|q| := by
    simp only [abs_mul]
    gcongr
  have j : |b*K*((H-|z|)*q)| = |m.rot| *K*(H-|z|)*|q| := by
    simp only [abs_mul,e,abs_of_nonneg v,abs_of_nonneg (sub_nonneg.mpr a)]
    ring
  have i := sq_nonneg (|m.rot| *|q|-K*H/2)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at i
  linarith only [i,(abs_le.mp s).1,(abs_le.mp j.le).1]

def lever (m : Marked) (c r : ℝ) (s : ℝ) :=
  torque m s+normal m s*(radius m s-c)+r*(radius m s-c)^2/2

theorem lever_rate (h : m.Anchored) (c r s : ℝ) : HasDerivAt (lever m c r)
    (-m.rot*radial m s^2-(m.curve.k s-r)*(radius m s-c)*radial m s) s := by
  have a := (radius_rate h s).sub_const c
  apply (((torque_rate h s).add ((normal_rate h s).mul a)).add
    (((a.pow 2).const_mul r).div_const 2)).congr_deriv
  linear_combination -(radial m s) * (project m s).symm

def gauge (m : Marked) (c r K H b : ℝ) (s : ℝ) :=
  (-m.rot)*lever m c r s + (b*K)*shape H (radius m s-c)

theorem gauge_period (m : Marked) (c r K H b : ℝ) :
    Function.Periodic (gauge m c r K H b) m.curve.period := by
  intro s
  simp only [gauge,lever,torque_period m s,normal_period m s,radius_period m s]

theorem gauge_rate (h : m.Anchored) (c r K H b s : ℝ) :
    HasDerivAt (gauge m c r K H b)
      ((-m.rot)*(-m.rot*radial m s^2-(m.curve.k s-r)*(radius m s-c)*radial m s) +
      (b*K)*((H-|radius m s-c|)*radial m s)) s :=
  ((lever_rate h c r s).const_mul (-m.rot)).add
    (((shape_rate H _).comp s ((radius_rate h s).sub_const c)).const_mul (b*K))

end

end ClosedSimilarity.ShapeMoments.Contact
