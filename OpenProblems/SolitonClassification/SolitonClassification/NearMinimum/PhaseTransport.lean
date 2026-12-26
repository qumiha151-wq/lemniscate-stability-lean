import SolitonClassification.NearMinimum.PhaseWeights

/-! # Uniform transverse and angular control on long phase segments -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral PhaseOrder
namespace Cubic

variable {k b d r : ℕ → ℝ} {F G : ℕ → Arc} {σ H D U K a C t ε : ℝ} {φ : ℕ → ℕ}

def delta (d : ℕ → ℝ) (F G : ℕ → Arc) (h : Arc → ℝ → ℝ) (n : ℕ) :=
  diff (d n) (h (F n)) (h (G n))

def inlet (d : ℕ → ℝ) (F G : ℕ → Arc) (n : ℕ) := ((F n).P-(G n).P)/d n

def payload (d : ℕ → ℝ) (F G : ℕ → Arc) (n : ℕ) :=
  ((G n).P*(G n).B-(F n).P*(F n).B)/d n

def Init (d : ℕ → ℝ) (F G : ℕ → Arc) (h : Arc → ℝ → ℝ) :=
  ∀ᶠ a in atTop, Tendsto (fun n => delta d F G h n a) atTop (𝓝 0)

def Sweep (C H σ : ℝ) (k b d : ℕ → ℝ) (F G : ℕ → Arc) :=
  ∀ᶠ a in atTop, ∀ᶠ n in atTop, ∀ t∈Icc a (b n),
    Window C H (k n) σ (d n) t (F n) (G n)

structure Travel (H σ : ℝ) (k b d : ℕ → ℝ) (F G : ℕ → Arc) : Prop where
  high : 0<H
  crest : σ^2=1
  slow : Tendsto k atTop (𝓝 0)
  long : Tendsto b atTop atTop
  tip : ∀ᶠ n in atTop, 0<k n ∧ k n*b n=H
  band : ∃ C>0, Sweep C H σ k b d F G
  mass : Init d F G Arc.m
  along : Init d F G Arc.W
  across : Init d F G Arc.J

namespace Travel
variable (w : Travel H σ k b d F G)
include w

theorem transit (u : Tendsto (inlet d F G) atTop (𝓝 D)) :
    Run k b (delta d F G Arc.m) (delta d F G Arc.W) D := by
  obtain ⟨C,p,h⟩ := w.band
  obtain ⟨K,v⟩ := estimate C H
  have l := w.high
  refine ⟨w.long,K,H,(C*H)⁻¹*H^3/6,by positivity,_,u,
    fun n => (G n).source (k n) σ,?_⟩
  filter_upwards [eventually_gt_atTop 0,h,w.mass,w.along] with a i z x y
  refine ⟨x,y,?_⟩
  filter_upwards [w.tip,ready w.slow l a,z] with n j q e
  have s := segment v i j.1 w.crest p l j.2 q e
  exact ⟨s.1,j.2.le,s.2.1⟩

theorem torque (u : Tendsto (payload d F G) atTop (𝓝 D)) :
    Run k b (fun _ _ => 0) (delta d F G Arc.J) D := by
  obtain ⟨C,p,h⟩ := w.band
  obtain ⟨K,v⟩ := estimate C H
  have l := w.high
  refine ⟨w.long,K,H,1*H^3/6,by positivity,_,u,fun n => charge (k n) σ,?_⟩
  filter_upwards [eventually_gt_atTop 0,h,w.across] with a i z y
  refine ⟨tendsto_const_nhds,y,?_⟩
  filter_upwards [w.tip,ready w.slow l a,z] with n j q e
  have s := segment v i j.1 w.crest p l j.2 q e
  exact ⟨s.2.2.1,j.2.le,s.2.2.2⟩

end Travel
end Cubic

end

/-! ## Uniform decay for inverse powers and corrected angles -/

section
open Spiral PhaseOrder
namespace Cubic

variable {k b d r : ℕ → ℝ} {F G : ℕ → Arc} {σ H D U K a C t ε : ℝ} {φ : ℕ → ℕ}
variable {M N : ℕ → ℝ → ℝ}

theorem thin (m : ℕ) (i : 0<m) (K : ℝ)
    (r : ∀ᶠ a in atTop, ∀ᶠ n in atTop, ∀ t∈Icc a (b n), |M n t|≤K/t^m) :
    Vanishes b M := by
  intro ε h
  have v := ((tendsto_pow_atTop i.ne' : Tendsto (fun x : ℝ => x^m) atTop atTop).const_div_atTop K)
  obtain ⟨A,l⟩ := eventually_atTop.1 (v.eventually_lt_const h)
  obtain ⟨a,u,z⟩ := ((eventually_ge_atTop A).and r).exists
  exact ⟨a,z.mono fun _ e _ k => (e _ k).trans_lt (l _ (u.trans k.1))⟩

theorem integrable_error {a b K : ℝ} {f : ℝ → ℝ} (p : 0<a) (q : a≤b) (j : 0<K)
    (i : ∀ t∈Icc a b, ∃ x, HasDerivAt f x t ∧ |x|≤K/t^2) :
    |f b-f a|≤K/a := by
  have l : ∀ t∈Icc a b, HasDerivAt (fun s => K/s) (-(K/t^2)) t := by
    intro t v
    have w := p.trans_le v.1
    apply (((hasDerivAt_const t K).div (hasDerivAt_id' t) w.ne')).congr_deriv
    ring
  have h := Ray.rises (f:=fun s => f s-K/s) q (by
    intro t v
    obtain ⟨x,d,e⟩ := i t v
    exact ⟨_,d.sub (l _ v),sub_nonneg.mpr (abs_le.mp e).1⟩)
  have z := Ray.rises (f:=fun s => -f s-K/s) q (by
    intro t v
    obtain ⟨x,d,e⟩ := i t v
    exact ⟨_,d.neg.sub (l _ v),sub_nonneg.mpr (neg_le_neg (abs_le.mp e).2)⟩)
  have e := div_nonneg j.le (p.le.trans q)
  exact abs_le.mpr ⟨by linarith only [e,h],by linarith only [e,z]⟩

/-- A uniformly small correction and an integrable derivative suffice.
Only the uncorrected quantity needs a fixed-time limit. -/
theorem controlled (i : 0<K) (h : Vanishes b (M-N))
    (j : ∀ᶠ a in atTop, Tendsto (fun n => M n a) atTop (𝓝 0))
    (p : ∀ᶠ a in atTop, ∀ᶠ n in atTop, ∀ t∈Icc a (b n),
      ∃ x, HasDerivAt (N n) x t ∧ |x|≤K/t^2) : Vanishes b M := by
  intro ε e
  have q : 0<ε/4 := by positivity
  obtain ⟨x,h⟩ := h _ q
  have r := (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_div_atTop K
  obtain ⟨a,l,w,u,f,v⟩ := ((eventually_ge_atTop x).and ((eventually_gt_atTop 0).and
    ((r.eventually_lt_const q).and (j.and p)))).exists
  refine ⟨a,?_⟩
  filter_upwards [v,h,f.abs.eventually_lt_const (by simpa using q : |(0:ℝ)|<ε/4)]
    with n g m k t z
  have y := integrable_error (f:=N n) w z.1 i (fun _ s => g _ ⟨s.1,s.2.trans z.2⟩)
  have c := abs_lt.mp (m t ⟨l.trans z.1,z.2⟩)
  have d := abs_lt.mp (m a ⟨l,z.1.trans z.2⟩)
  simp only [Pi.sub_apply] at c d
  change K/a<ε/4 at u
  have o := abs_le.mp y
  exact abs_lt.mpr ⟨by linarith only [abs_lt.mp k,c,d,o,u],by linarith only [abs_lt.mp k,c,d,o,u]⟩

end Cubic

end

/-! ## Control of the transverse coordinate, the raw impact and the angle -/

section
open Spiral PhaseOrder
namespace Cubic

variable {k b d r : ℕ → ℝ} {F G : ℕ → Arc} {σ H D U K a C t ε : ℝ} {φ : ℕ → ℕ}

def Arc.impact (f : Arc) (t : ℝ) := t*f.A t*f.Y t

theorem Arc.Motion.impact {f : Arc} {k t : ℝ} (h : f.Motion k σ t) :
    f.J t-f.impact t=t⁻¹^2*(f.point k σ t).jump := by
  have j := h.valid.impact
  change f.Y t=t⁻¹*((f.J t-t⁻¹^2*(f.point k σ t).jump)/f.A t) at j
  rw [Arc.impact,j]
  field_simp [h.pos.ne',h.amp.ne']
  ring

namespace Travel
variable (w : Travel H σ k b d F G)
include w

theorem transverse : Vanishes b (delta d F G Arc.Y) := by
  obtain ⟨C,_,h⟩ := w.band
  obtain ⟨K,v⟩ := estimate C H
  apply thin 1 (by decide) K
  filter_upwards [h] with a x
  filter_upwards [x] with n l t i
  have q := l t i
  have e : ∀ f : Arc, f.Motion (k n) σ t → f.Y t=t⁻¹*(f.point (k n) σ t).offset :=
    fun _ r => r.valid.impact
  rw [delta,diff,e _ q.joint.left,e _ q.joint.right,←mul_sub,mul_div_assoc]
  simpa only [pow_one] using scaled q.pos (q.errors v).offset.gap 1

theorem impact : Vanishes b (delta d F G Arc.J-delta d F G Arc.impact) := by
  obtain ⟨C,_,h⟩ := w.band
  obtain ⟨K,v⟩ := estimate C H
  apply thin 2 (by decide) K
  filter_upwards [h] with a x
  filter_upwards [x] with n l t i
  have q := l t i
  simp only [Pi.sub_apply,delta,diff]
  rw [←sub_div,sub_sub_sub_comm,q.joint.right.impact,q.joint.left.impact,←mul_sub,mul_div_assoc]
  exact scaled q.pos (q.errors v).jump.gap 2

theorem angular (j : Init d F G Arc.L) : Vanishes b (delta d F G Arc.L) := by
  obtain ⟨C,_,h⟩ := w.band
  obtain ⟨K,v⟩ := estimate C H
  apply controlled (N:=delta d F G (fun f => f.corr σ)) v.pos _ j
  · filter_upwards [h] with a x
    filter_upwards [x] with n l t i
    have q := l t i
    exact ⟨_,q.joint.angle (d n),scaled q.pos (q.errors v).errL.gap 2⟩
  apply thin 3 (by decide) K
  filter_upwards [h] with a x
  filter_upwards [x] with n l t i
  have q := l t i
  simp only [Pi.sub_apply,delta,diff,Arc.corr]
  rw [←sub_div,sub_sub_sub_comm,sub_sub_cancel,sub_sub_cancel,←mul_sub,mul_div_assoc]
  exact scaled q.pos (q.errors v).turn.gap 3

end Travel
end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Travel.transit
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Travel.torque
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.thin
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.controlled
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Travel.transverse
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Travel.impact
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Travel.angular
