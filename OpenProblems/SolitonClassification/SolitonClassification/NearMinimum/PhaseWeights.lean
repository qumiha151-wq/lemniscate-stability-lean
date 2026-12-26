import SolitonClassification.NearMinimum.WaveDifferences

/-! # Control and definite input for both wave comparison systems -/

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

variable {k σ H C K d t a b u v : ℝ} {f g : Arc}

/-- Bounds for the weights. The first weight dominates the second one
up to the fixed length H of the scaled interval. -/
structure Weights (k σ H t : ℝ) : Prop where
  coef : 0 ≤ 9/2*slope σ t^2 ∧ 9/2*slope σ t^2≤6
  drive : 0≤weight k σ t ∧ weight k σ t≤3*H*k
  torque : 0≤charge k σ t ∧ charge k σ t≤3*H^2*k
  compare : charge k σ t≤H*weight k σ t

theorem weights (p : 0<t) (j : 0<k) (l : k*t≤H) (e : σ^2=1) :
    Weights k σ H t := by
  obtain ⟨a,b,_,v⟩ := bounds e t
  have y := (mul_pos j p).trans_le l
  have h : k*t*u σ t≤H := (mul_le_of_le_one_right (mul_pos j p).le b).trans l
  have w : 0≤weight k σ t := by unfold weight;positivity
  have q : weight k σ t≤3*H*k := by
    unfold weight
    linarith only [mul_le_mul_of_nonneg_left h j.le]
  have r : charge k σ t=k*t*weight k σ t := by unfold charge weight;ring
  have c : charge k σ t≤H*weight k σ t := by rw [r];gcongr
  refine ⟨⟨by positivity,?_⟩,⟨w,q⟩,⟨by rw [r];positivity,c.trans ?_⟩,c⟩
  · nlinarith only [abs_le.mp v |>.1,abs_le.mp v |>.2]
  linarith only [mul_le_mul_of_nonneg_left q y.le]

theorem denom (p : 0<u) (q : 0<v) (h : u⁻¹≤C) (i : v⁻¹≤C) :
    (u*v*(u^2+u*v+v^2))⁻¹ ≤ C^4 := by
  have j : 0<C := (inv_pos.mpr p).trans_le h
  have k : (u*v*(u^2+u*v+v^2))⁻¹≤(u*v*(u*v))⁻¹ := by
    apply inv_anti₀ (by positivity)
    gcongr
    linarith only [sq_nonneg u,sq_nonneg v]
  refine k.trans ?_
  rw [←sq,←inv_pow,mul_inv_rev,show C^4=(C*C)^2 by ring]
  gcongr

end Cubic

end

/-! ## Bounds on the source and positive coupling coefficients -/

section
open Spiral PhaseOrder
namespace Cubic

variable {k σ H C K d t a b u v : ℝ} {f g : Arc}

structure Window (C H k σ d t : ℝ) (f g : Arc) : Prop where
  joint : Arc.Joint f g k σ t
  scale : 0<k
  length : k*t≤H
  crest : σ^2=1
  power : 0<f.P
  close : Close C d (f.point k σ t) (g.point k σ t)

namespace Window
variable (r : Window C H k σ d t f g)
include r

theorem pos : 0<t := r.joint.left.pos
theorem h : 0<H := (mul_pos r.scale r.pos).trans_le r.length
theorem c : 0<C := r.power.trans_le (le_trans (le_abs_self _) r.close.P.left)
theorem coeff : Weights k σ H t := weights r.pos r.scale r.length r.crest

theorem source :
    0≤g.source k σ t ∧ g.source k σ t≤(3*H*C)*k ∧
    (C*H)⁻¹*charge k σ t≤g.source k σ t := by
  have a := r.joint.right.amp
  have h := r.h
  have c := r.c
  have w := r.coeff.drive
  have u : (g.A t)⁻¹≤C := r.close.Ai.2
  have v : g.A t≤C := le_trans (le_abs_self _) r.close.A.right
  unfold Arc.source
  refine ⟨div_nonneg w.1 a.le,?_,?_⟩
  · rw [div_eq_mul_inv,mul_right_comm _ C]
    exact mul_le_mul w.2 u (by positivity) (by have := r.scale;positivity)
  rw [inv_mul_eq_div,div_le_div_iff₀ (by positivity) a]
  exact (mul_le_mul r.coeff.compare v a.le (mul_nonneg h.le w.1)).trans_eq (by ring)

theorem link :
    0≤f.link g k σ t ∧ f.link g k σ t≤(3*H*C*C^4)*k := by
  have a := r.joint.left.amp
  have b := r.joint.right.amp
  have h := r.h
  have c := r.c
  have k' := r.scale
  have p := r.power
  have v : f.P≤C := le_trans (le_abs_self _) r.close.P.left
  have i := denom a b r.close.Ai.1 r.close.Ai.2
  obtain ⟨u,w⟩ := r.coeff.drive
  unfold Arc.link
  refine ⟨by positivity,?_⟩
  rw [div_eq_mul_inv,show 3*H*C*C^4*k=3*H*k*C*C^4 by ring]
  exact mul_le_mul (mul_le_mul w v p.le (by positivity)) i (by positivity) (by positivity)

end Window
end Cubic

end

/-! ## Pointwise estimates for the two comparison systems -/

section
open Spiral PhaseOrder
namespace Cubic

variable {k σ H C K d t a b u v : ℝ} {f g : Arc}

/-- One comparison constant works for both systems. -/
structure Estimate (C H K : ℝ) : Prop where
  pos : 0<K
  link : 3*H*C*C^4≤K
  drive : 3*H*C≤K
  torque : 3*H^2≤K
  err : ∀ ⦃d s r⦄, Close C d s r → Errors K d s r

theorem Errors.mono {s r : State} (e : Errors C d s r) (a : C≤K) : Errors K d s r :=
  ⟨e.errM.mono a,e.errW.mono a,e.errJ.mono a,e.errL.mono a,
    e.turn.mono a,e.jump.mono a,e.offset.mono a⟩

theorem estimate (C H : ℝ) : ∃ K, Estimate C H K := by
  obtain ⟨K,p,r⟩ := uniform_errors C
  let T := max K (max (3*H*C*C^4) (max (3*H*C) (3*H^2)))
  exact ⟨T,p.trans_le (le_max_left ..),by unfold T;simp,by unfold T;simp,
    by unfold T;simp,fun _ _ _ h => (r h).mono (le_max_left ..)⟩

theorem scaled {e : ℝ} (p : 0<t) (h : |e|≤K) (m : ℕ) :
    |t⁻¹^m*e|≤K/t^m := by
  rw [abs_mul,abs_of_pos (by positivity : 0<t⁻¹^m),inv_pow,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right h (by positivity)

namespace Window
variable (r : Window C H k σ d t f g)
include r

theorem errors (m : Estimate C H K) : Errors K d (f.point k σ t) (g.point k σ t) :=
  m.err r.close

theorem gain (m : Estimate C H K) :
    ∃ x y l v, HasDerivAt (diff d f.m g.m) x t ∧ HasDerivAt (diff d f.W g.W) y t ∧
      0≤l ∧ l≤6 ∧ 0≤v ∧ v≤K*k ∧ 0≤g.source k σ t ∧ g.source k σ t≤K*k ∧
      |t*x+3*diff d f.m g.m t-l*diff d f.W g.W t|≤K/t ∧
      |y-v*diff d f.m g.m t-g.source k σ t*((f.P-g.P)/d)|≤K/t^2 := by
  obtain ⟨_,p,j⟩ := r.joint.mass d
  obtain ⟨_,q,h⟩ := r.joint.position d
  have c := r.coeff.coef
  refine ⟨_,_,_,_,p,q,c.1,c.2,r.link.1,
    r.link.2.trans (mul_le_mul_of_nonneg_right m.link r.scale.le),r.source.1,
    r.source.2.1.trans (mul_le_mul_of_nonneg_right m.drive r.scale.le),?_,?_⟩
  · rw [j]
    simpa only [pow_one] using scaled r.pos (r.errors m).errM.gap 1
  rw [h]
  exact scaled r.pos (r.errors m).errW.gap 2

theorem spin (m : Estimate C H K) :
    ∃ y, HasDerivAt (diff d f.J g.J) y t ∧
      0≤charge k σ t ∧ charge k σ t≤K*k ∧
      |y-charge k σ t*((g.P*g.B-f.P*f.B)/d)|≤K/t^2 := by
  obtain ⟨_,p,j⟩ := r.joint.transverse d
  exact ⟨_,p,r.coeff.torque.1,r.coeff.torque.2.trans
    (mul_le_mul_of_nonneg_right m.torque r.scale.le),by
      rw [j];exact scaled r.pos (r.errors m).errJ.gap 2⟩

end Window
end Cubic

end

/-! ## Both comparison systems over a complete phase segment -/

section
open Spiral PhaseOrder
namespace Cubic

variable {k σ H C K d t a b u v : ℝ} {f g : Arc}

/-- Comparison laws and definite input on one phase segment. -/
theorem segment (m : Estimate C H K) (p : 0<a) (i : 0<k) (j : σ^2=1)
    (h : 0<C) (l : 0<H) (e : k*b=H) (q : k^3*(a^3+4)≤H^3/2)
    (w : ∀ t∈Icc a b, Window C H k σ d t f g) :
    Law k a b K ((f.P-g.P)/d) (g.source k σ) (diff d f.m g.m) (diff d f.W g.W) ∧
    Pulse (g.source k σ) a b ((C*H)⁻¹*H^3/6) ∧
    Law k a b K ((g.P*g.B-f.P*f.B)/d) (charge k σ) (fun _ => 0) (diff d f.J g.J) ∧
    Pulse (charge k σ) a b (1*H^3/6) := by
  refine ⟨⟨p,i.le,m.pos,fun _ r => (w _ r).gain m⟩,?_,⟨p,i.le,m.pos,?_⟩,?_⟩
  · exact pulse j (by positivity) i e q (fun _ r => (w _ r).source.2.2)
  · intro t r
    obtain ⟨y,x,u,v,z⟩ := (w t r).spin m
    have a := m.pos
    have b := (w t r).pos
    exact ⟨_,_,0,0,hasDerivAt_const t 0,x,le_rfl,by norm_num,le_rfl,
      by positivity,u,v,by simpa using (div_nonneg a.le b.le : 0≤K/t),by simpa using z⟩
  exact pulse j zero_lt_one i e q (fun _ _ => by rw [one_mul];exact le_rfl)

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.weights
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.denom
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Window.source
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Window.link
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Window.gain
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Window.spin
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.segment
