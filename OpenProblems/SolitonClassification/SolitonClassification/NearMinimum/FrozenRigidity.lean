import SolitonClassification.NearMinimum.PastEquation

/-! # The linearized support circle excludes a nonzero corrected variation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Spiral
namespace Passage

namespace Past
variable {v : Vector4} {Y : ℝ → Vector4} {σ q β x t C L a b H : ℝ}
variable {f g : Leg} {h : ℝ → ℝ}

def product (v : Vector4) (f : Leg) (t : ℝ) :=
  (track v).F t*f.F t+(track v).G t*f.G t

theorem Linear.product_d (u : Linear v β f) (i : t<0) :
    HasDerivAt (product v f) 0 t := by
  apply (((Past.dF v t).mul (u.dF t i)).add ((Past.dG v t).mul (u.dG t i))).congr_deriv
  unfold velocity
  dsimp
  ring

theorem past_const {z : ℝ → ℝ} (d : ∀ t<0, HasDerivAt z 0 t)
    (h : Tendsto z atBot (𝓝 0)) (i : t<0) : z t=0 := by
  have k : Tendsto z atBot (𝓝 (z t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot t] with x e
    have a := Ray.rises (f:=z) e (fun _ j => ⟨0,d _ (j.2.trans_lt i),le_rfl⟩)
    have b := Ray.rises (f:=fun x => -z x) e
      (fun _ j => ⟨_,(d _ (j.2.trans_lt i)).neg,by norm_num⟩)
    exact le_antisymm (neg_le_neg_iff.mp b) a
  exact tendsto_nhds_unique k h

theorem Linear.orthogonal (u : Linear v β f) (c : Calm v)
    (b : ∀ t≤0, |f.F t|≤2) (g : Tendsto f.G atBot (𝓝 0)) (i : t<0) :
    product v (fixed v β f) t=0 := by
  have a : Tendsto (track v).F atBot (𝓝 0) := by
    simpa [track,Spiral.axis] using (tendsto_pi_nhds.mp c.back 2).neg
  have l : Tendsto (track v).G atBot (𝓝 1) := tendsto_pi_nhds.mp c.back 3
  have h : Tendsto (product v f) atBot (𝓝 0) := by
    have k := a.zero_mul_isBoundedUnder_le (g:=f.F)
      (isBoundedUnder_of_eventually_le (a:=2)
        ((eventually_le_atBot (0:ℝ)).mono fun t j => by simpa using b t j))
    have b := k.add (l.mul g)
    rw [mul_zero,add_zero] at b
    exact b
  have m := past_const (fun _ => u.product_d) h i
  rw [←m]
  simp only [product,fixed,velocity]
  ring

theorem vertical (c : Calm v) (o : product v f t=0) (i : t≤0) :
    |f.G t|≤|f.F t| := by
  have a : |(track v).F t|≤1/2 := by
    simp only [track,abs_neg]
    linarith only [(c.bounds i).2.2.1]
  have b : 1/2≤|(track v).G t| := (c.vertical i).trans (le_abs_self _)
  have e := congrArg abs (eq_neg_of_add_eq_zero_left o)
  rw [abs_mul,abs_neg,abs_mul] at e
  linarith only [e,mul_le_mul_of_nonneg_right a (abs_nonneg (f.F t)),
    mul_le_mul_of_nonneg_right b (abs_nonneg (f.G t))]

end Past
end Passage

end

/-! ## An at most linear cost for removing the time stretch -/

section
open Excess Spiral
namespace Passage

namespace Past
variable {v : Vector4} {Y : ℝ → Vector4} {σ q β x t C L a b H : ℝ}
variable {f g : Leg} {h : ℝ → ℝ}

theorem velocity_bound (c : Calm v) (i : t≤0) :
    |(velocity v).k t|≤2 ∧ |(velocity v).v t|≤2 ∧ |(velocity v).F t|≤2 := by
  obtain ⟨x,y,z,u⟩ := c.bounds i
  have s : |(track v).k t|≤1 := by change |ice v t 0|≤1;linarith only [x]
  have w : |(track v).G t|≤2 := by
    change |ice v t 3|≤2
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp u]
  simp only [velocity]
  refine ⟨by change |ice v t 1|≤2;linarith only [y],(abs_sub _ _).trans ?_,?_⟩
  · have a : |(track v).F t|≤1 := by simp only [track,abs_neg];linarith only [z]
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [a,pow_le_one₀ (abs_nonneg _) s (n:=3)]
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) s).trans w

def Bounded (f : Leg) :=
  ∀ t≤0, |f.k t|≤2 ∧ |f.v t|≤2 ∧ |f.F t|≤2

theorem Bounded.growth (w : Bounded f) (c : Calm v) (β : ℝ) :
    LinearGrowth (fixed v β f) := by
  refine ⟨2+2*|β|,by positivity,?_⟩
  intro t j
  have h {u v : ℝ} (a : |u|≤2) (b : |v|≤2) : |u-β*t*v|≤(2+2*|β|)*(32-t) := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonpos j]
    linarith only [a,j,abs_nonneg β,mul_le_mul_of_nonneg_left b
      (mul_nonneg (abs_nonneg β) (neg_nonneg.mpr j))]
  obtain ⟨x,y,z⟩ := w _ j
  obtain ⟨k,l,m⟩ := velocity_bound c j
  exact ⟨h x k,h y l,h z m⟩

end Past
end Passage

end

/-! ## The support identity controls the perturbation of the three-cycle -/

section
open Excess Spiral
namespace Passage

namespace Past
variable {v : Vector4} {Y : ℝ → Vector4} {σ q β x t C L a b H : ℝ}
variable {f g : Leg} {h : ℝ → ℝ}

theorem Linear.forced (u : Linear v 0 f) (c : Calm v) (m : ∀ t<0, product v f t=0)
    (r : b<0) (l : 0<L) (s : 0≤C) (k : Capped f weight a b C) :
    Forced f weight a b (L+C/20) := by
  refine ⟨by positivity,?_⟩
  intro t j
  have i := j.2.trans_lt r
  have n := ((slow r.le).pos t j).le
  have p := mul_nonneg l.le n
  have q := mul_nonneg s n
  obtain ⟨x,_,z⟩ := k.components j
  have y := (vertical c (m _ i) i.le).trans z
  obtain ⟨d,_,_,w⟩ := c.bounds i.le
  have h : |(track v).k t|≤1/100 := by change |ice v t 0|≤_;linarith only [d]
  have g : |(track v).G t-1|≤1/100 := by change |ice v t 3-1|≤_;linarith only [w]
  refine ⟨0,-(3*(track v).k t^2/2)*f.k t,((track v).G t-1)*f.k t+(track v).k t*f.G t,
    (u.dk _ i).congr_deriv (by ring),(u.dv _ i).congr_deriv (by ring),
    (u.dF _ i).congr_deriv (by ring),?_,?_,?_⟩
  · rw [abs_zero]
    linarith only [p,q]
  · have e : |-(3*(track v).k t^2/2)|≤1/100 := by
      rw [abs_neg,abs_of_nonneg (by positivity : 0≤3*(track v).k t^2/2)]
      have j := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at j
      linarith
    rw [abs_mul]
    linarith only [p,q,mul_le_mul e x (abs_nonneg _) (by norm_num)]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [p,q,mul_le_mul g x (abs_nonneg _) (by norm_num),
    mul_le_mul h y (abs_nonneg _) (by norm_num)]

structure ContinuousLeg (f : Leg) : Prop where
  k : Continuous f.k
  v : Continuous f.v
  F : Continuous f.F
  G : Continuous f.G

theorem ContinuousLeg.size (k : ContinuousLeg f) : Continuous f.size :=
  ((k.k.pow 2).add (k.v.pow 2)).add (k.F.pow 2)

theorem ContinuousLeg.total (k : ContinuousLeg f) : Continuous f.total :=
  (k.k.add k.v).add k.F

theorem ContinuousLeg.correct (k : ContinuousLeg f) (v : Vector4) (β : ℝ) :
    ContinuousLeg (fixed v β f) := by
  have a : Continuous (track v).k := continuous_iff_continuousAt.mpr fun t =>
    (dk v t).continuousAt
  have b : Continuous (track v).v := continuous_iff_continuousAt.mpr fun t =>
    (dv v t).continuousAt
  have c : Continuous (track v).F := continuous_iff_continuousAt.mpr fun t =>
    (dF v t).continuousAt
  have d : Continuous (track v).G := continuous_iff_continuousAt.mpr fun t =>
    (dG v t).continuousAt
  have h : Continuous (fun x : ℝ => β*x) := continuous_const.mul continuous_id
  exact ⟨k.k.sub (h.mul b), k.v.sub (h.mul (c.sub ((a.pow 3).div_const 2))),
    k.F.sub (h.mul (d.mul a)),k.G.sub (h.mul (a.neg.mul c))⟩

end Past
end Passage

end

/-! ## The homogeneous corrected solution vanishes on the closed past half-line -/

section
open Excess Spiral
namespace Passage

namespace Past
variable {v : Vector4} {Y : ℝ → Vector4} {σ q β x t C L a b H : ℝ}
variable {f g : Leg} {h : ℝ → ℝ}

theorem Linear.rigid (u : Linear v β f) (c : Calm v) (e : ContinuousLeg f)
    (d : Bounded f) (m : Tendsto f.G atBot (𝓝 0)) (z : f.total 0=0) (i : t≤0) :
    (fixed v β f).state t=0 := by
  have h := e.correct v β
  have k {x : ℝ} (r : x<0) := u.orthogonal c (fun _ j => (d _ j).2.2) m r
  have y : (fixed v β f).total 0=0 := by simpa [fixed,Leg.total] using z
  have l (x : ℝ) (j : x≤0) := zero (d.growth c β) h.size h.total.continuousAt y
    (fun _ _ r _ a _ b g => u.correct.forced c (fun _ => k) r a b g) j
  have g : (fixed v β f).G t=0 := by
    have b (x : ℝ) (j : x<0) : (fixed v β f).G x=0 := by
      have a := vertical c (k j) j.le
      rw [(l _ j.le).2.2,abs_zero,abs_nonpos_iff] at a
      exact a
    rcases i.eq_or_lt with rfl|j
    · have a := (h.G.continuousAt (x:=0)).continuousWithinAt (s:=Iio 0)
      exact tendsto_nhds_unique a (tendsto_const_nhds.congr'
        (eventually_mem_nhdsWithin.mono fun _ j => (b _ j).symm))
    exact b _ j
  obtain ⟨r,s,a⟩ := l _ i
  funext j
  fin_cases j <;> simp [Leg.state,r,s,a,g]

end Past
end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Past.Linear.orthogonal
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Past.vertical
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Past.Bounded.growth
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Past.Linear.forced
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Past.ContinuousLeg.correct
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Past.Linear.rigid
