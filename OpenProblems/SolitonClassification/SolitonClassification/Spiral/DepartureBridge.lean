import SolitonClassification.Spiral.RotatingMotion

/-! # Exact matching and positive growth on a fixed slow interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)
namespace Arc
variable (w : Arc L A q K)

def elapsed (t : ℝ) := w.slow*t
def fast (s : ℝ) := w.R^4*s

theorem fast_pos : 0<w.R^4 := pow_pos w.pos _

@[simp] theorem elapsed_fast (t : ℝ) : w.elapsed (w.fast t)=t := by
  unfold elapsed slow fast
  have h := w.pos
  field_simp

@[simp] theorem fast_elapsed (t : ℝ) : w.fast (w.elapsed t)=t := by
  unfold elapsed slow fast
  have h := w.pos
  field_simp

theorem time_eq (t : ℝ) : w.time (w.elapsed t) = w.station t := by
  unfold elapsed slow time station
  have h := w.pos
  field_simp

theorem support_link (t : ℝ) : w.factor*w.motion.Y (w.elapsed t) =
    (((w.zoom t 3:ℝ):ℂ)+w.zoom t 2*Complex.I)*dir w.x (w.station t) := by
  change w.factor*(vec w.x (w.time (w.elapsed t))/(w.R:ℂ)^3)=_
  have g : w.factor*vec w.x (w.station t) =
      ((G w.x (w.station t):ℂ)-F w.x (w.station t)*Complex.I)*dir w.x (w.station t) := by
    simpa only [factor,Complex.ofReal_one] using support_vec w.x (w.station t)
  rw [w.time_eq,←mul_div_assoc,g]
  simp [zoom]
  have h := w.nc
  field_simp
  ring

theorem stress_link (t : ℝ) : w.motion.W (w.elapsed t) =
    (w.slow:ℂ) * ((((w.zoom t 0^2/2:ℝ):ℂ)+w.zoom t 1*Complex.I)*dir w.x (w.station t)) := by
  rw [w.motionW]
  change stress w.x (w.time (w.elapsed t))/(w.R:ℂ)^6=_
  rw [w.time_eq,stress]
  simp [zoom,slow]
  have h := w.nc
  field_simp

theorem length_link (t : ℝ) :
    lengthSq (w.zoom t) = ‖w.factor*w.motion.Y (w.elapsed t)‖^2 := by
  rw [w.support_link,norm_mul,dir_norm,mul_one,Complex.sq_norm,Complex.normSq_add_mul_I,
    Frame.lengthSq,add_comm]

theorem mag_link (t : ℝ) : w.slow * mag (w.zoom t) = ‖w.motion.W (w.elapsed t)‖ := by
  rw [w.stress_link,norm_mul,norm_mul,dir_norm,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos w.slow_pos]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg _),Complex.sq_norm,Complex.normSq_add_mul_I]
  rfl

theorem mag_fast (t : ℝ) : w.slow * mag (w.zoom (w.fast t)) = ‖w.motion.W t‖ := by
  rw [w.mag_link,w.elapsed_fast]

end Arc

end

/-! ## Lower stress hypotheses near the point of departure -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {M C D : ℝ}

def reach : ℝ := 1/1000
theorem reach_pos : 0<reach := by unfold reach; norm_num

def ready (w : Arc L A q K) : Prop := 3/4 ≤ ‖w.motion.Y 0‖ ∧ ‖w.motion.W 0‖≤reach

namespace Arc
variable (w : Arc L A q K)

theorem factor_one : 1≤‖w.factor‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp [factor]

theorem local_size (i : s ∈ Icc (0:ℝ) reach) (v : ready w) :
    1/2 ≤ ‖w.motion.Y s‖ ∧ ‖w.motion.Y s‖≤2 ∧ ‖w.motion.W s‖≤1/100 := by
  have j := Start.shiftY w.motion s
  have h := w.start.shiftW s
  rw [abs_of_nonneg i.1] at j h
  have r : s≤1/1000 := i.2
  have u := norm_sub_norm_le (w.motion.Y s) (w.motion.Y 0)
  have m := norm_sub_norm_le (w.motion.Y 0) (w.motion.Y s)
  rw [norm_sub_rev] at m
  refine ⟨by linarith only [m,v.1,j,r],by linarith only [u,j,w.baseY,r],?_⟩
  have g : ‖w.motion.W 0‖≤1/1000 := v.2
  linarith only [h,norm_sub_norm_le (w.motion.W s) (w.motion.W 0),g,r,
    pow_le_pow_left₀ i.1 r 2]

theorem zone (v : ready w) (m : 4≤M) (i : w.elapsed t ∈ Icc (0:ℝ) reach) :
    Frame.Zone M w.slow w.b (w.zoom t) := by
  obtain ⟨j,k,l⟩ := w.local_size i v
  have u : ‖w.factor*w.motion.Y (w.elapsed t)‖≤M := by
    rw [norm_mul]
    exact (mul_le_mul w.factor_bound k (norm_nonneg _) (by norm_num)).trans (by linarith)
  have h : 1/2 ≤ ‖w.factor*w.motion.Y (w.elapsed t)‖ := by
    rw [norm_mul]
    exact j.trans (le_mul_of_one_le_left (norm_nonneg _) w.factor_one)
  refine ⟨w.pitch_one,?_,?_,?_⟩
  · rw [w.length_link]
    exact pow_le_pow_left₀ (norm_nonneg _) u 2
  · rw [w.length_link]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) h 2]
  · rw [w.mag_link,abs_of_nonneg (norm_nonneg _)]
    exact l

end Arc

end

/-! ## Matching at slow time zero -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {M C D : ℝ}

namespace Far
variable (e : Far z B)
include e

theorem generator : Tendsto (fun n => (z n).motion.D) atTop (𝓝 1) := by
  simpa [Arc.motion,Arc.factor] using
    ((e.speed_zero.ofReal.mul_const Complex.I).const_add 1)

theorem startY : Tendsto (fun n => (z n).motion.Y 0) atTop (𝓝 1) := by
  have d := e.segment.tendsto_at (right_mem_Icc.mpr (show (0:ℝ)≤1 by norm_num))
  simpa only [Arc.motionY,add_zero,Complex.ofReal_one] using d

theorem startW : Tendsto (fun n => (z n).motion.W 0) atTop (𝓝 0) := by
  have d := e.no_stress.tendsto_at (right_mem_Icc.mpr (show (0:ℝ)≤1 by norm_num))
  simpa only [Arc.motionW,add_zero] using d

theorem prepared : ∀ᶠ n in atTop, ready (z n) := by
  have u := e.startY.norm
  have v := e.startW.norm
  rw [norm_one] at u
  rw [norm_zero] at v
  filter_upwards [u.eventually_const_lt (by norm_num : (3:ℝ)/4<1),
    v.eventually_lt_const reach_pos] with n a b
  exact ⟨a.le,b.le⟩

theorem slow_zero : Tendsto (fun n => (z n).slow) atTop (𝓝 0) :=
  (e.power (i:=4) (by decide)).const_div_atTop _

theorem early (t : ℝ) : Tendsto (fun n => (z n).elapsed t) atTop (𝓝 0) := by
  simpa [Arc.elapsed] using e.slow_zero.mul_const t

theorem long (k : 0<t) : Tendsto (fun n => (z n).fast t) atTop atTop :=
  (e.power (i:=4) (by decide)).atTop_mul_const k

theorem extract : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y W,
    Convergence (fun n => (z (φ n)).motion) Y W :=
  open_compact (fun n => (z n).start) e.generator (e.power (i:=6) (by decide))

end Far

end

/-! ## Entry into the one-sided growth region along the actual sequence -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {M C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

structure Entry (w : Arc L A q K) (M C s : ℝ) : Prop where
  ready : Spiral.ready w
  time : 0<s
  above : gate M C+2*C<drop (w.zoom s)

theorem Far.enter (e : Far z B) (M C : ℝ) :
    ∃ s : ℝ, 0<s ∧ ∀ᶠ n in atTop, Entry (z n) M C s := by
  obtain ⟨p,u,k,_⟩ := e.full_limit
  obtain ⟨_,_,_,h,_⟩ := u.signed
  obtain ⟨s,i,j⟩ := ((eventually_gt_atTop (0:ℝ)).and (h.eventually
    (eventually_gt_atTop (gate M C+2*C)))).exists
  have d : gate M C+2*C<drop (ice p s) := j
  have f := (Frame.drop_c.tendsto _).comp (k.value s)
  refine ⟨s,i,?_⟩
  filter_upwards [e.prepared,f.eventually_const_lt d] with n a b
  exact ⟨a,i,b⟩

namespace Entry
variable {w : Arc L A q K} (v : Entry w M C s)
include v

theorem zones (m : 4≤M) (y : w.elapsed t ≤ reach) :
    ∀ x ∈ Icc s t, Frame.Zone M w.slow w.b (w.zoom x) := by
  intro x i
  exact w.zone v.ready m ⟨mul_nonneg w.slow_pos.le (v.time.le.trans i.1),
    (mul_le_mul_of_nonneg_left i.2 w.slow_pos.le).trans y⟩

theorem large (k : Budget M C) (m : 4≤M) (u : s≤t) (y : w.elapsed t ≤ reach) :
    Band M w.slow w.b (w.zoom t) ∧
      gate M C+(t-s)/24 ≤ M*mag (w.zoom t) :=
  k.lower w.system u (v.zones m y) v.above

theorem scale (k : Budget M C) (m : 4≤M) (u : 2*s≤t) (y : w.elapsed t ≤ reach) :
    Band M w.slow w.b (w.zoom t) ∧ t ≤ 48*M*mag (w.zoom t) :=
  k.scale w.system (v.zones m y) v.above ⟨by linarith only [u,v.time],le_rfl⟩ u

theorem outer (k : Budget M C) (m : 4≤M) (u : 2*s≤w.fast t) (i : t≤reach) :
    t ≤ 48*M*‖w.motion.W t‖ := by
  have a := (v.scale k m u (by rwa [w.elapsed_fast])).2
  have j := mul_le_mul_of_nonneg_left a w.slow_pos.le
  rw [← w.mag_fast]
  change w.elapsed (w.fast t) ≤ _ at j
  rw [w.elapsed_fast] at j
  linarith only [j]

end Entry

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Arc.support_link
#print axioms ClosedSimilarity.Limits.Spiral.Arc.stress_link
#print axioms ClosedSimilarity.Limits.Spiral.Arc.mag_link
#print axioms ClosedSimilarity.Limits.Spiral.Arc.zone
#print axioms ClosedSimilarity.Limits.Spiral.Far.prepared
#print axioms ClosedSimilarity.Limits.Spiral.Far.extract
#print axioms ClosedSimilarity.Limits.Spiral.Far.enter
#print axioms ClosedSimilarity.Limits.Spiral.Entry.scale
#print axioms ClosedSimilarity.Limits.Spiral.Entry.outer
