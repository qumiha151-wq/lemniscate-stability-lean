import SolitonClassification.Spiral.RotatingDiameter

/-! # A lower bound from time zero to every interior return time -/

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

variable {M C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

namespace Inlet
variable (h : Inlet q p)
include h

theorem drop_order : Monotone (fun t => drop (ice p t)) := by
  let u := h.toCalm.orbit
  exact monotone_of_deriv_nonneg (f:=u.h)
    (fun t => (u.h_hasDerivAt t).differentiableAt)
    (fun t => by rw [(u.h_hasDerivAt t).deriv]; exact sq_nonneg _)

theorem drop_pos : 0<drop (ice p 0) := by
  have u : Tendsto (fun t => drop (ice p t)) atBot (𝓝 0) := by
    simpa [axis,Frame.drop,Frame.rad,Function.comp_def] using
      (Frame.drop_c.tendsto _).comp h.back
  have l : 0 ≤ drop (ice p (-1)) := le_of_tendsto u
    ((eventually_le_atBot (-1)).mono fun _ i => h.drop_order i)
  let o := h.toCalm.orbit
  have d := strictMonoOn_of_deriv_pos (f := o.h) (convex_Iic (0:ℝ))
    (fun x _ => (o.h_hasDerivAt x).continuousAt.continuousWithinAt)
    (by
      intro x hx
      rw [(o.h_hasDerivAt x).deriv]
      exact sq_pos_of_pos (h.triple (interior_subset hx : x ∈ Iic (0:ℝ))).2.2)
  exact l.trans_lt (d (show (-1:ℝ) ∈ Iic (0:ℝ) by simp) self_mem_Iic (by norm_num))

theorem floor_le (k : 0≤t) : drop (ice p 0) ≤ mag (ice p t) := by
  have l := h.toCalm.unit t
  have a := Frame.frame_sq (ice p t)
  rw [Frame.lengthSq,l,mul_one] at a
  refine (h.drop_order k).trans (le_of_sq_le_sq ?_ (Frame.mag0 _))
  change drop (ice p t)^2 ≤ mag (ice p t)^2
  rw [Frame.drop,neg_sq]
  linarith only [a,sq_nonneg (Frame.side (ice p t))]

end Inlet

theorem Far.initial_floor (e : Far z B) (s : ℝ) :
    ∃ d : ℝ, 0<d ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) s, d≤mag ((z n).zoom t) := by
  obtain ⟨p,h,_,_⟩ := e.full_limit
  refine ⟨drop (ice p 0)/2,_root_.half_pos h.drop_pos,
    e.uniform isCompact_Icc (fun w t => drop (ice p 0)/2 ≤ mag (w.zoom t)) ?_⟩
  intro v g t i y _ u
  have a := (Frame.mag_c.tendsto _).comp ((g.matched h).zoom u)
  exact (a.eventually_const_lt ((half_lt_self h.drop_pos).trans_le
    (h.floor_le i.1))).mono (fun _ k => k.le)

end

/-! ## A common stress and support cap on bounded slow times -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {M C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

def cap (T : ℝ) := 10*(2+T)^2
theorem cap_size (u : 0<T) : 4≤cap T := by
  unfold cap
  nlinarith only [u,sq_nonneg T]

namespace Arc
variable (w : Arc L A q K)

theorem envelope (i : t ∈ Icc (0:ℝ) T) :
    lengthSq (w.zoom (w.fast t)) ≤ cap T^2 ∧
      ‖w.motion.W t‖≤ cap T := by
  have a := w.start.point_bound t
  have b := w.start.stress_bound t
  rw [abs_of_nonneg i.1] at a b
  rw [w.length_link,w.elapsed_fast,norm_mul]
  unfold cap
  have n := i.1.trans i.2
  constructor
  · apply pow_le_pow_left₀ (by positivity)
    refine (mul_le_mul w.factor_bound a (norm_nonneg _) (by norm_num)).trans ?_
    linarith only [n,i.2,sq_nonneg T]
  · linarith only [n,b,i.2,pow_le_pow_left₀ i.1 i.2 2,sq_nonneg T]

theorem band (i : t ∈ Icc (0:ℝ) T) (p : 0<mag (w.zoom (w.fast t))) :
    Band (cap T) w.slow w.b (w.zoom (w.fast t)) := by
  obtain ⟨l,u⟩ := w.envelope i
  exact ⟨p,w.pitch_one,l,by rw [w.mag_fast,abs_of_nonneg (norm_nonneg _)];exact u⟩

theorem slow_one : w.slow ≤ 1 := div_le_self zero_le_one (one_le_pow₀ w.rn)

theorem end_scale {d : ℝ} (p : 0<d) (n : 0<T) (i : t≤T) (l : d≤‖w.motion.W t‖) :
    1+w.fast t ≤ (1+T)/d*mag (w.zoom (w.fast t)) := by
  have y : 0≤1+T := by positivity
  apply le_of_mul_le_mul_left _ w.slow_pos
  rw [mul_add,mul_one,show w.slow*w.fast t=t from w.elapsed_fast t,←mul_assoc,
    mul_comm w.slow, mul_assoc _ w.slow, w.mag_fast]
  exact (add_le_add w.slow_one i).trans (by
    simpa only [div_mul_cancel₀ _ p.ne'] using
      mul_le_mul_of_nonneg_left l (div_nonneg y p.le))
end Arc

end

/-! ## No loss of stress between the fast and slow scales -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {M C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

structure Corridor (w : Arc L A q K) (D T : ℝ) : Prop where
  pos : 0<D
  time : 0<T
  upper : ∀ t ∈ Icc (0:ℝ) T, 1+w.fast t ≤ D*mag (w.zoom (w.fast t))

namespace Corridor
variable {w : Arc L A q K} (h : Corridor w D T)
include h

theorem band (i : t ∈ Icc (0:ℝ) T) :
    Band (cap T) w.slow w.b (w.zoom (w.fast t)) := by
  have p : 0≤w.fast t := mul_nonneg w.fast_pos.le i.1
  apply w.band i
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by linarith only [p]) (h.upper t i)) h.pos.le

theorem lower (i : t ∈ Icc (0:ℝ) T) : w.slow+t ≤ D*‖w.motion.W t‖ := by
  have k := mul_le_mul_of_nonneg_left (h.upper _ i) w.slow_pos.le
  rw [mul_add,mul_one,show w.slow*w.fast t=t from w.elapsed_fast t] at k
  rw [←w.mag_fast]
  linarith only [k]

theorem positive (i : t ∈ Icc (0:ℝ) T) : 0<‖w.motion.W t‖ :=
  pos_of_mul_pos_right ((add_pos_of_pos_of_nonneg w.slow_pos i.1).trans_le (h.lower i)) h.pos.le

theorem stretch (i : t ∈ Icc (0:ℝ) (w.fast T)) :
    Band (cap T) w.slow w.b (w.zoom t) ∧ t≤D*mag (w.zoom t) := by
  have k : w.elapsed t ∈ Icc (0:ℝ) T := by
    refine ⟨mul_nonneg w.slow_pos.le i.1,?_⟩
    exact (mul_le_mul_of_nonneg_left i.2 w.slow_pos.le).trans (w.elapsed_fast T).le
  have b := h.band k
  have m := h.upper _ k
  rw [w.fast_elapsed] at b m
  exact ⟨b,by linarith only [m]⟩

end Corridor

theorem Far.corridor (e : Far z B) (u : 0<T) (v : T<endTime) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ n in atTop, Corridor (z n) D T := by
  have l := cap_size u
  obtain ⟨C,k⟩ := Frame.budgets (M:=cap T) (by linarith only [l])
  obtain ⟨s,j,h⟩ := e.enter (cap T) C
  obtain ⟨a,p,f⟩ := e.initial_floor (2*s+1)
  have g := min_le_left T reach
  obtain ⟨b,m,x⟩ := e.lower_on (S:=Icc (min T reach) T) isCompact_Icc
    (fun _ i => ⟨(lt_min u reach_pos).trans_le i.1,i.2.trans_lt v⟩) ⟨T,g,le_rfl⟩
  let D := max (max ((2*s+2)/a) (96*cap T)) ((1+T)/b)
  have d : 0<D := lt_of_lt_of_le (by positivity : 0<(1+T)/b) (le_max_right _ _)
  refine ⟨D,d,?_⟩
  filter_upwards [h,f,x] with n y i r
  refine ⟨d,u,?_⟩
  intro t ht
  let w := z n
  have o : 0≤w.fast t := mul_nonneg w.fast_pos.le ht.1
  have U : (2*s+2)/a ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have V : 96*cap T ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have W : (1+T)/b ≤ D := le_max_right _ _
  have P := Frame.mag0 (w.zoom (w.fast t))
  rcases le_total (w.fast t) (2*s+1) with q|q
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right U P)
    have j := mul_le_mul_of_nonneg_left (i _ ⟨o,q⟩) (by positivity : 0≤(2*s+2)/a)
    rw [div_mul_cancel₀ _ p.ne'] at j
    linarith only [q,j]
  rcases le_total t reach with c|c
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right V P)
    have g := (y.scale k l (t:=w.fast t) (by linarith only [q])
      (by rwa [w.elapsed_fast])).2
    linarith only [j,g,q]
  · exact (w.end_scale m u ht.2 (r _ ⟨(min_le_right _ _).trans c,ht.2⟩)).trans
      (mul_le_mul_of_nonneg_right W P)

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Inlet.drop_pos
#print axioms ClosedSimilarity.Limits.Spiral.Far.initial_floor
#print axioms ClosedSimilarity.Limits.Spiral.Arc.band
#print axioms ClosedSimilarity.Limits.Spiral.Arc.end_scale
#print axioms ClosedSimilarity.Limits.Spiral.Corridor.lower
#print axioms ClosedSimilarity.Limits.Spiral.Corridor.stretch
#print axioms ClosedSimilarity.Limits.Spiral.Far.corridor
