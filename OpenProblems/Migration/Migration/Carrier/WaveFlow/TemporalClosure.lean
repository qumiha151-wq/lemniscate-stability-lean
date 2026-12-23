import Migration.Carrier.WaveFlow.MixedAlgebra

/-! # Closure of time regularity under differentiation and nonlinear operations -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
namespace Slow
namespace Time
open Frequency
open scoped BoundedContinuousFunction
open Axis
variable {b : Box} {z : Space} {f g : Fn} {r : ℝ}

def Evolves (b : Box) (f g : Fn) : Prop :=
  ∀ z, b.inside z → ∀ r : ℝ, r<0 → HasDerivAt (f z) (g z r) r

namespace Evolves
variable (h : Evolves b f g) (u : Basic b f) (v : Basic b g)

include h u v

theorem closed (e : b.inside z) (k : r≤0) :
    HasDerivWithinAt (f z) (g z r) (Iic 0) r := by
  rcases k.eq_or_lt with rfl|k
  · apply hasDerivWithinAt_Iic_of_tendsto_deriv (s:=Iio 0)
      (fun y hy => (h z e y hy).differentiableAt.differentiableWithinAt)
      ((u.past e le_rfl).mono Iio_subset_Iic_self) self_mem_nhdsWithin
    exact ((v.past e le_rfl).mono Iio_subset_Iic_self).tendsto.congr'
      (Eventually.mono self_mem_nhdsWithin fun y hy => (h z e y hy).deriv.symm)
  · exact (h z e r k).hasDerivWithinAt

theorem commute (i : Axis) : Evolves b (i.diff f) (i.diff g) := by
  intro z e r k
  suffices p : HasDerivAt (fun t => i.diff f (i.move z (i.coord z)) t)
      (i.diff g (i.move z (i.coord z)) r) r by rwa [i.center] at p
  refine exchange (t:=r) (x:=i.coord z)
    (f:=fun t y => f (i.move z y) t) (g:=fun t y => g (i.move z y) t)
    (h:=fun t y => i.diff f (i.move z y) t) (k:=fun t y => i.diff g (i.move z y) t)
    ?_ ((v.diff i).joint e k i)
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds k),
    continuousAt_snd.eventually (i.near e)] with y a c
  have m := u.partial_rule i _ c y.1 (le_of_lt a)
  have n := v.partial_rule i _ c y.1 (le_of_lt a)
  rw [(i.shift z y.2).1,(i.shift z y.2).2] at m n
  exact ⟨h _ c _ a,m,n⟩

end Evolves

def Regular (b : Box) : ℕ → Fn → Prop
  | 0, f => Basic b f
  | j+1, f => Basic b f ∧ ∃ g, Regular b j g ∧ Evolves b f g

namespace Regular

variable {n : ℕ}

theorem basic (h : Regular b n f) : Basic b f := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem down (h : Regular b (n+1) f) : Regular b n f := by
  induction n generalizing f with
  | zero => exact h.basic
  | succ n ih =>
    obtain ⟨d,g,i,j⟩ := h
    exact ⟨d,g,ih i,j⟩

theorem congr (h : Regular b n f) (a : Same b f g) : Regular b n g := by
  cases n with
  | zero => exact h.basic.congr a
  | succ n =>
    obtain ⟨u,v,d,w⟩ := h
    refine ⟨u.congr a,v,d,fun z e r k => (w z e r k).congr_of_eventuallyEq ?_⟩
    exact (ge_mem_nhds k).mono fun t ht => (a z e t ht).symm

theorem diff (h : Regular b n f) (i : Axis) : Regular b n (i.diff f) := by
  induction n generalizing f with
  | zero => exact h.basic.diff i
  | succ n ih =>
    obtain ⟨u,v,d,w⟩ := h
    exact ⟨u.diff i,_,ih d,w.commute u d.basic i⟩

theorem fixed (h : Regular b n f) : Regular b n (freeze f) := by
  induction n generalizing f with
  | zero => exact h.basic.fixed
  | succ n ih =>
    obtain ⟨u,v,d,w⟩ := h
    exact ⟨u.fixed,_,ih d,fun _ e => w _ (Box.at_zero e)⟩

end Regular
end Time
end Slow

end

/-! ## Finite-order time regularity is preserved by the full nonlinear algebra -/

section
namespace Slow
namespace Time
open Frequency
open scoped BoundedContinuousFunction
open Axis
variable {b : Box} {z : Space} {f g : Fn} {r : ℝ}

def linear (f : Fn) : Fn := freeze f + scale (fun p => p.2.1) (freeze (Axis.step.diff f))

theorem Evolves.linear (h : Evolves b f g) (u : Basic b f) (v : Basic b g) :
    Evolves b (Time.linear f) (Time.linear g) := by
  intro z e r k
  have i := Box.at_zero e
  exact (h _ i r k).add (((h.commute u v Axis.step) _ i r k).const_mul z.1.2.1)

namespace Regular
variable {n : ℕ}

theorem add (h : Regular b n f) (k : Regular b n g) : Regular b n (f+g) := by
  induction n generalizing f g with
  | zero => exact h.basic.add k.basic
  | succ n ih =>
    obtain ⟨u,_,p,s⟩ := h
    obtain ⟨v,_,q,t⟩ := k
    exact ⟨u.add v,_,ih p q,fun z e r i => (s z e r i).add (t z e r i)⟩

theorem mul (h : Regular b n f) (k : Regular b n g) : Regular b n (f*g) := by
  induction n generalizing f g with
  | zero => exact h.basic.mul k.basic
  | succ n ih =>
    have a := h.down
    have c := k.down
    obtain ⟨u,_,p,s⟩ := h
    obtain ⟨v,_,q,t⟩ := k
    exact ⟨u.mul v,_,(ih p c).add (ih a q),fun z e r i => (s z e r i).mul (t z e r i)⟩

theorem scale (h : Regular b n f) {c : Point → ℝ} (d : ContDiff ℝ ∞ c) :
    Regular b n (Time.scale c f) := by
  induction n generalizing f with
  | zero => exact h.basic.scale d
  | succ n ih =>
    obtain ⟨u,_,p,s⟩ := h
    exact ⟨u.scale d,_,ih p,fun z e r i => (s z e r i).const_mul _⟩

theorem product (h : Regular b n f) (k : Regular b n g) : Regular b n (timesOne f g) :=
  k.add (h.mul k)

theorem invSq (h : Regular b n f) : Regular b n (Time.invSq f) := by
  induction n generalizing f with
  | zero => exact h.basic.invSq
  | succ n ih =>
    have a := h.down
    have c := ih a
    obtain ⟨u,v,p,s⟩ := h
    refine ⟨u.invSq,invChange f v,(c.product (c.product (a.mul p))).scale contDiff_const,
      fun z e r i => ?_⟩
    rw [invChange_eq]
    exact inv_rule (s z e r i)

theorem neg (h : Regular b n f) : Regular b n (-f) :=
  (h.scale (c:=fun _ => -1) contDiff_const).congr fun _ _ _ _ => by simp [Time.scale]

theorem sub (h : Regular b n f) (k : Regular b n g) : Regular b n (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem linear (h : Regular b n f) : Regular b n (Time.linear f) :=
  h.fixed.add ((h.diff Axis.step).fixed.scale contDiff_snd.fst)

end Regular
end Time
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.Evolves.closed
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.Evolves.commute
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.Regular.diff
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.Evolves.linear
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.Regular.invSq
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.Regular.linear
