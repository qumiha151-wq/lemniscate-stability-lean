import LengthGrowth.LongChords.PositionCompactness

/-! # Bounded-loss slices and convergence of spatial primitives -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}

namespace Frame
variable (w : Frame h ε C d)

theorem cost_increment (b : 2*h≤1) (x) : 2*h*w.localCost x≤√(2*h*C*d) := by
  have i := mul_pos (by norm_num : (0:ℝ)<2) w.hpos
  have e : avg (2*h) w.a x≤d/(2*h) :=
    (local_to_total w.aper w.ca w.a0 i b x).trans (div_le_div_of_nonneg_right w.budget i.le)
  have k : w.localCost x^2≤C*avg (2*h) w.a x :=
    avg_square i w.cpos w.cr w.cg w.ca w.c0 w.a0 w.cost (w.mass x)
  have j := mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_left e w.cpos.le))
    (sq_nonneg (2*h))
  apply le_sqrt_of_sq_le
  rw [mul_pow]
  exact j.trans_eq (by field_simp)

theorem spatial_stress (b : 2*h≤1) (i : y∈Icc x (x+2*h)) :
    |w.V y-w.V x|≤√(2*h*C*d) :=
  (w.increment w.cV (fun t => (w.dV t).hasDerivAt) w.cr w.r0 w.slope i).trans
    (w.cost_increment b x)

end Frame

end Recovery

end

/-! ## A sequence of slices with bounded dissipation -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}

namespace Material
open Evolution Evolution.Sequence
variable {e₁ d₁ : ℕ → ℝ} {F J : ℕ → ℝ → ℝ} {Y : ℝ → ℝ}

structure Samples (e₁ d₁ : ℕ → ℝ) (C D : ℝ) (F J : ℕ → ℝ → ℝ) : Prop where
  high : Tendsto e₁ atTop (𝓝 0)
  small : ∀ n,e₁ n≤1/2
  cost : ∀ n,d₁ n≤D
  frame : ∀ n,∀ h∈Icc (e₁ n) 1,∃ w : Frame h (e₁ n) C (d₁ n),F n=w.X ∧ J n=w.V

namespace Samples
variable (u₁ : Samples e₁ d₁ C D F J)
include u₁

theorem cont (n) : Continuous (J n) ∧ ∀ x,|J n x|≤C := by
  obtain ⟨w,_,q⟩ := u₁.frame n (1/2) ⟨u₁.small n,by norm_num⟩
  rw [q]
  exact ⟨w.dV.continuous,w.vbd⟩

theorem bound : 0<C ∧ 0≤D := by
  obtain ⟨w,_⟩ := u₁.frame 0 (1/2) ⟨u₁.small 0,by norm_num⟩
  exact ⟨w.cpos,w.dpos.trans (u₁.cost 0)⟩

theorem oscill (n) (r : h∈Icc (e₁ n) (1/2)) (s : dist x y≤2*h) :
    dist (J n x) (J n y)≤√(2*h*C*D) := by
  obtain ⟨w,_,q⟩ := u₁.frame n h ⟨r.1,r.2.trans (by norm_num)⟩
  rw [q,Real.dist_eq]
  rw [Real.dist_eq,abs_le] at s
  have i : 2*h≤1 := by linarith only [r.2]
  have a := w.hpos
  have b := w.cpos
  refine le_trans (b:=√(2*h*C*d₁ n)) ?_
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (u₁.cost n) (by positivity)))
  rcases le_total y x with t|t
  · exact w.spatial_stress i ⟨t,by linarith only [s.2]⟩
  rw [abs_sub_comm]
  exact w.spatial_stress i ⟨t,by linarith only [s.1]⟩

end Samples
end Material

end Recovery

end

/-! ## Spatial compactness of stresses at bounded loss -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}

namespace Material
open Evolution Evolution.Sequence
variable {e₁ d₁ : ℕ → ℝ} {F J : ℕ → ℝ → ℝ} {Y : ℝ → ℝ}

namespace Samples
variable (u₁ : Samples e₁ d₁ C D F J)
include u₁

theorem tight : Compactness.Tight (Icc 0 1) J := by
  intro e p
  have z : Tendsto (fun h : ℝ => √(2*h*C*D)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((((tendsto_id.mono_left
      (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).const_mul 2).mul_const C).mul_const D).sqrt
  obtain ⟨h,a,b,l⟩ := ((show ∀ᶠ h : ℝ in 𝓝[>] 0,0<h from self_mem_nhdsWithin).and
    ((show ∀ᶠ h : ℝ in 𝓝[>] 0,h<1/2 from mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).and (z.eventually (gt_mem_nhds p)))).exists
  have i : 0<h := a
  refine ⟨2*h,by positivity,?_⟩
  filter_upwards [u₁.high.eventually (gt_mem_nhds i)] with n t
  intro x _ y _ m
  exact (u₁.oscill n ⟨t.le,b.le⟩ m.le).trans_lt l

theorem extract :
    ∃ j : ℕ → ℕ,StrictMono j ∧ ∃ g,ContinuousOn g (Icc 0 1) ∧
      TendstoUniformlyOn (J ∘ j) g atTop (Icc 0 1) :=
  Compactness.subsequence isCompact_Icc (fun n x _ => (u₁.cont n).2 x)
    (fun n => (u₁.cont n).1.continuousOn) u₁.tight

theorem reindex {j : ℕ → ℕ} (a : Tendsto j atTop atTop) :
    Samples (e₁ ∘ j) (d₁ ∘ j) C D (F ∘ j) (J ∘ j) :=
  ⟨u₁.high.comp a,fun n => u₁.small (j n),fun n => u₁.cost (j n),fun n => u₁.frame (j n)⟩

end Samples
end Material

end Recovery

end

/-! ## Convergence of the spatial primitives -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}

namespace Material
open Evolution Evolution.Sequence
variable {e₁ d₁ : ℕ → ℝ} {F J : ℕ → ℝ → ℝ} {Y : ℝ → ℝ}

namespace Samples
variable (u₁ : Samples e₁ d₁ C D F J)
include u₁

variable (c₁ : ∀ x∈Icc 0 1,Tendsto (fun n => F n x) atTop (𝓝 (Y x)))
include c₁

theorem primitive (b : x∈Icc 0 1) :
    Tendsto (fun n => prim (J n) x) atTop (𝓝 (Y x-Y 0)) := by
  have r := (c₁ x b).sub (c₁ 0 (left_mem_Icc.mpr zero_le_one))
  have p := u₁.bound.1
  have l : Tendsto (fun n => 2*e₁ n*C+e₁ n*√(2*C*D)) atTop (𝓝 0) := by
    simpa using ((u₁.high.const_mul 2).mul_const C).add (u₁.high.mul_const (√(2*C*D)))
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (by
    simpa only [add_zero] using l.add (tendsto_iff_dist_tendsto_zero.mp r))
  filter_upwards with n
  obtain ⟨w,i,j⟩ := u₁.frame n 1 ⟨(u₁.small n).trans (by norm_num),le_rfl⟩
  apply le_trans (dist_triangle _ (F n x-F n 0) _)
  apply add_le_add_left
  rw [dist_comm,Real.dist_eq,i,j]
  exact (primitive_error w b).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (u₁.cost n) (by positivity))) w.ep.le))

end Samples
end Material

end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Frame.cost_increment
#print axioms LengthGrowth.LongChords.Recovery.Frame.spatial_stress
#print axioms LengthGrowth.LongChords.Recovery.Material.Samples.oscill
#print axioms LengthGrowth.LongChords.Recovery.Material.Samples.extract
#print axioms LengthGrowth.LongChords.Recovery.Material.Samples.reindex
#print axioms LengthGrowth.LongChords.Recovery.Material.Samples.primitive
