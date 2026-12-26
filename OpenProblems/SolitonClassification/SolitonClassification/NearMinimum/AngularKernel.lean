import SolitonClassification.NearMinimum.SharedPhase

/-! # Two energy identities for the angular kernel of the radial return -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
namespace Core

variable {a b c d x s t u v : ℝ}

/-- Physical arclength linearization at the straight return. The angle is
measured relative to a fixed direction. -/
structure Mode where
  θ : ℝ → ℝ
  k : ℝ → ℝ
  v : ℝ → ℝ
  F : ℝ → ℝ
  at_zero : ContinuousAt θ 0 ∧ ContinuousAt k 0 ∧ ContinuousAt v 0 ∧ ContinuousAt F 0
  dθ : ∀ s>0, HasDerivAt θ (k s) s
  dk : ∀ s>0, HasDerivAt k (v s) s
  dv : ∀ s>0, HasDerivAt v (F s) s
  dF : ∀ s>0, HasDerivAt F (s*k s) s

namespace Mode
variable (f : Mode)

def boundary (s : ℝ) := f.k s*f.v s-f.F s*f.θ s
def energy (s : ℝ) := f.boundary s+s*f.θ s^2/2

theorem dE (i : 0<s) :
    HasDerivAt f.energy (f.v s^2+f.θ s^2/2) s := by
  have b := ((f.dk s i).mul (f.dv s i)).sub ((f.dF s i).mul (f.dθ s i))
  exact (b.add (((hasDerivAt_id' s).mul ((f.dθ s i).pow 2)).div_const 2)).congr_deriv
    (by simp only [Pi.pow_apply];ring)

theorem zero_cont : ContinuousAt f.energy 0 := by
  obtain ⟨a,b,c,d⟩ := f.at_zero
  exact ((b.mul c).sub (d.mul a)).add ((continuousAt_id.mul (a.pow 2)).div_const 2)

theorem increasing : MonotoneOn f.energy (Ici 0) := by
  have p (x : ℝ) (h : x∈_root_.interior (Ici (0:ℝ))) : 0<x := by
    rw [interior_Ici] at h; exact h
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro x j
    rcases (show 0≤x from j).eq_or_lt with rfl|i
    · exact f.zero_cont.continuousWithinAt
    exact (f.dE i).continuousAt.continuousWithinAt
  · exact fun x h => (f.dE (p x h)).differentiableAt.differentiableWithinAt
  intro x h
  rw [(f.dE (p x h)).deriv]
  positivity

/-- Subtract a constant before dividing the energy by arclength.
This will remove any requirement on the decay rate of the angle. -/
theorem dRatio (a : ℝ) (i : 0<s) :
    HasDerivAt (fun t => (f.energy t-a)/t)
      ((s*f.v s^2+(a-f.boundary s))/s^2) s := by
  apply (((f.dE i).sub_const a).div (hasDerivAt_id' s) i.ne').congr_deriv
  unfold energy;ring

end Mode
end Core

end

/-! ## No decay rate is needed to determine the sign of the boundary form -/

section
namespace Core

variable {a b c d x s t u v : ℝ}

namespace Mode
variable {f g : Mode}

structure Ends (f : Mode) : Prop where
  angle : Tendsto f.θ atTop (𝓝 0)
  cross : Tendsto f.boundary atTop (𝓝 0)

structure Decays (f : Mode) : Prop where
  angle : Tendsto f.θ atTop (𝓝 0)
  curvature : Tendsto f.k atTop (𝓝 0)
  slope : Tendsto f.v atTop (𝓝 0)
  load : Tendsto f.F atTop (𝓝 0)

theorem Decays.ends (l : Decays f) : Ends f := by
  have k := (l.curvature.mul l.slope).sub (l.load.mul l.angle)
  rw [zero_mul,sub_zero] at k
  exact ⟨l.angle,k⟩

theorem Ends.ratio (l : Ends f) (a : ℝ) :
    Tendsto (fun t => (f.energy t-a)/t) atTop (𝓝 0) := by
  have k := ((l.cross.sub_const a).div_atTop tendsto_id).add ((l.angle.pow 2).div_const 2)
  rw [zero_pow (by decide : 2≠0),zero_div,zero_add] at k
  apply k.congr'
  filter_upwards [eventually_gt_atTop 0] with t h
  simp only [energy,id_eq]
  field_simp
  ring

theorem Ends.nonpos (l : Ends f) (i : 0≤s) : f.energy s≤0 := by
  apply le_of_forall_pos_le_add
  intro ε p
  rw [zero_add]
  obtain ⟨x,h⟩ := ((l.cross.eventually_lt_const p).and
    (eventually_gt_atTop s)).exists_forall_of_atTop
  have q := i.trans_lt (h x le_rfl).2
  have b : (f.energy x-ε)/x≤0 := by
    apply ge_of_tendsto (l.ratio ε)
    filter_upwards [eventually_ge_atTop x] with t g
    refine Ray.rises (f:=fun t => (f.energy t-ε)/t) g ?_
    intro y j
    have u := q.trans_le j.1
    exact ⟨_,f.dRatio ε u,div_nonneg
      (add_nonneg (mul_nonneg u.le (sq_nonneg _)) (sub_nonneg.mpr (h y j.1).1.le))
      (sq_nonneg _)⟩
  rw [div_le_iff₀ q,zero_mul] at b
  exact (f.increasing i q.le (h x le_rfl).2.le).trans (sub_nonpos.mp b)

end Mode
end Core

end

/-! ## An elementary vanishing theorem on the physical half-line -/

section
namespace Core

variable {a b c d x s t u v : ℝ}

namespace Mode
variable {f g : Mode}

def Zero (f : Mode) :=
  ∀ s≥0, f.θ s=0 ∧ f.k s=0 ∧ f.v s=0 ∧ f.F s=0

theorem zero_rate {z : ℝ → ℝ} {d : ℝ} (i : 0<s) (h : HasDerivAt z d s)
    (k : ∀ t>0, z t=0) : d=0 := by
  have p : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 s] z := by
    filter_upwards [lt_mem_nhds i] with t m
    exact (k t m).symm
  exact (h.congr_of_eventuallyEq p).unique (hasDerivAt_const _ _)

theorem value_zero {z : ℝ → ℝ} (h : ContinuousAt z 0) (k : ∀ t>0, z t=0)
    (i : 0≤s) : z s=0 := by
  rcases i.eq_or_lt with rfl|g
  · have m : Tendsto z (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t j
      exact (k t j).symm
    exact tendsto_nhds_unique h.continuousWithinAt m
  exact k s g

theorem Ends.vanish (l : Ends f) (i : 0≤f.energy 0) : Zero f := by
  have e (t : ℝ) (h : 0<t) : f.energy t=0 :=
    le_antisymm (l.nonpos h.le) (i.trans (f.increasing self_mem_Ici h.le h.le))
  have m (t : ℝ) (h : 0<t) : f.θ t=0 ∧ f.v t=0 := by
    have q := zero_rate h (f.dE h) e
    constructor
    · nlinarith only [q,sq_nonneg (f.v t)]
    nlinarith only [q,sq_nonneg (f.θ t)]
  obtain ⟨a,b,c,d⟩ := f.at_zero
  have p := fun t h => (m t h).1
  have q := fun t h => (m t h).2
  exact fun s j => ⟨value_zero a p j,value_zero b (fun t h => zero_rate h (f.dθ t h) p) j,
    value_zero c q j,value_zero d (fun t h => zero_rate h (f.dv t h) q) j⟩

end Mode
end Core

end

/-! ## Two opposite radial modes cannot have the same far direction -/

section
namespace Core

variable {a b c d x s t u v : ℝ}

namespace Mode
variable {f g : Mode}

/-- The two angular variations start in a common frame. Reversal changes
the curvature and the normal force by a sign and preserves the slope. -/
structure Glued (f g : Mode) : Prop where
  angle : g.θ 0=f.θ 0
  curvature : g.k 0= -f.k 0
  slope : g.v 0=f.v 0
  load : g.F 0= -f.F 0

theorem Glued.cancel (b : Glued f g) : f.energy 0+g.energy 0=0 := by
  simp only [energy,boundary,b.angle,b.curvature,b.slope,b.load]
  ring

theorem Glued.rigidity (b : Glued f g) (l : Ends f) (r : Ends g) : Zero f ∧ Zero g := by
  have h := b.cancel
  exact ⟨l.vanish (by linarith only [h,r.nonpos le_rfl]),
    r.vanish (by linarith only [h,l.nonpos le_rfl])⟩

def shift (f : Mode) (x : ℝ) : Mode where
  θ t := f.θ t-x
  k := f.k
  v := f.v
  F := f.F
  at_zero := ⟨f.at_zero.1.sub continuousAt_const,f.at_zero.2⟩
  dθ t h := (f.dθ t h).sub_const _
  dk := f.dk
  dv := f.dv
  dF := f.dF

structure Fades (f : Mode) (x : ℝ) : Prop where
  angle : Tendsto f.θ atTop (𝓝 x)
  curvature : Tendsto f.k atTop (𝓝 0)
  slope : Tendsto f.v atTop (𝓝 0)
  load : Tendsto f.F atTop (𝓝 0)

theorem Fades.shifted (h : Fades f x) : Decays (shift f x) := by
  have k := h.angle.sub_const x
  rw [sub_self] at k
  exact ⟨k,h.curvature,h.slope,h.load⟩

theorem common_direction (b : Glued f g) (l : Fades f x) (r : Fades g x) :
    Zero (shift f x) ∧ Zero (shift g x) := by
  have k : Glued (shift f x) (shift g x) :=
    ⟨congrArg (·-x) b.angle,b.curvature,b.slope,b.load⟩
  exact k.rigidity l.shifted.ends r.shifted.ends

theorem no_kernel (b : Glued f g) (a : f.θ 0=0) (l : Fades f x) (r : Fades g x) :
    x=0 ∧ Zero f ∧ Zero g := by
  obtain ⟨u,v⟩ := common_direction b l r
  have i : f.θ 0-x=0 := (u 0 le_rfl).1
  have e := (sub_eq_zero.mp i).symm.trans a
  subst x
  exact ⟨rfl,fun s h => ⟨by simpa [shift] using (u s h).1,(u s h).2⟩,
    fun s h => ⟨by simpa [shift] using (v s h).1,(v s h).2⟩⟩

end Mode
end Core

end

/-! ## A second increasing form fixes the sign of the total angle response -/

section
namespace Core

variable {a b c d x s t u v : ℝ}

namespace Mode
variable {f g : Mode}

def pairing (f : Mode) (s : ℝ) := f.k s*f.F s-f.v s^2/2

theorem pairing_d (f : Mode) (h : 0<s) : HasDerivAt f.pairing (s*f.k s^2) s := by
  apply (((f.dk s h).mul (f.dF s h)).sub (((f.dv s h).pow 2).div_const 2)).congr_deriv
  ring

theorem pairing_mono (f : Mode) : MonotoneOn f.pairing (Ici 0) := by
  have p (x : ℝ) (h : x∈_root_.interior (Ici (0:ℝ))) : 0<x := by
    rw [interior_Ici] at h; exact h
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro x j
    rcases (show 0≤x from j).eq_or_lt with rfl|i
    · obtain ⟨_,b,c,d⟩ := f.at_zero
      have m : ContinuousAt f.pairing 0 :=
        (b.mul d).sub ((c.pow 2).div_const 2)
      exact m.continuousWithinAt
    exact (f.pairing_d i).continuousAt.continuousWithinAt
  · exact fun x h => (f.pairing_d (p x h)).differentiableAt.differentiableWithinAt
  intro x h
  rw [(f.pairing_d (p x h)).deriv]
  exact mul_nonneg (p x h).le (sq_nonneg _)

theorem Fades.pair (h : Fades f x) : f.pairing 0≤0 := by
  have k := (h.curvature.mul h.load).sub ((h.slope.pow 2).div_const 2)
  rw [zero_pow (by decide : 2≠0),zero_div,zero_mul,sub_zero] at k
  apply ge_of_tendsto k
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t j
  exact f.pairing_mono self_mem_Ici j j

theorem Fades.strict (h : Fades f x) (l : f.k 0≠0) :
    f.k 0*f.v 0-f.F 0*(f.θ 0-x)<0 := by
  by_contra! i
  have a : 0≤(f.shift x).energy 0 := by
    simpa only [energy,boundary,shift,zero_mul,zero_div,add_zero] using i
  exact l ((h.shifted.ends.vanish a 0 le_rfl).2.1)

/-- The sign used in the angular matching row. -/
theorem positive_turn (h : Fades f x) (k : 0<f.k 0) (v : f.v 0=0) : f.θ 0<x := by
  have j := h.pair
  rw [pairing,v] at j
  have b := h.strict k.ne'
  rw [v,mul_zero] at b
  have l : f.F 0≤0 := nonpos_of_mul_nonpos_right (by linarith only [j]) k
  by_contra! p
  exact (mul_nonpos_of_nonpos_of_nonneg l (sub_nonneg.mpr p)).not_gt
    (by linarith only [b])

end Mode
end Core

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Core.Mode.dE
#print axioms ClosedSimilarity.Limits.NearMinimum.Core.Mode.dRatio
#print axioms ClosedSimilarity.Limits.NearMinimum.Core.Mode.Ends.nonpos
#print axioms ClosedSimilarity.Limits.NearMinimum.Core.Mode.Ends.vanish
#print axioms ClosedSimilarity.Limits.NearMinimum.Core.Mode.common_direction
#print axioms ClosedSimilarity.Limits.NearMinimum.Core.Mode.no_kernel
#print axioms ClosedSimilarity.Limits.NearMinimum.Core.Mode.positive_turn
