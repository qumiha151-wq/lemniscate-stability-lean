import LengthGrowth.LongChords.ForceDuality

/-! # Realizing work and dissipation on the actual sequence -/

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
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

namespace Geometry
variable (r₀ : PeriodicRegularPosition) (k₀ : 0<K)

open Oscillation.Rotor Planar Average
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
variable {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {r₁ : ℕ → ℝ}

def sampleMass (p : Flow T K M) (s) := (dataAt p (p.phys s)).density.mass
def frameAt (u₁ : Batch ps c C) (l : Projection) (n : ℕ) (s) (i : s∈Icc 0 1) :
    Axis c (bound c M) (scale (k₁ n)) (sampleMass (ps n) s) :=
  axisAt (u₁.smooth n) l (u₁.annulus n) (u₁.small n) ((ps n).within i)
theorem frame_aligned (u₁ : Batch ps c C) (n s i) :
    (frameAt u₁ first n s i).Aligned (frameAt u₁ second n s i) :=
  aligned _ _ _ ((u₁.annulus n).bounds (u₁.small n) ((ps n).within i)) _
theorem frame_cost (u₁ : Batch ps c C) (n s i) :
    (frameAt u₁ first n s i).cost=(ps n).loss ((ps n).phys s) := by
  have v := (ps n).within i
  exact ((lane (ps n) first _).integrals ((u₁.annulus n).bounds (u₁.small n) v)
    ((path (u₁.smooth n)).offset _)).1.trans (cost (ps n) v.1)

theorem frame_raw (u₁ : Batch ps c C) (l : Projection) (n s i) :
    (frameAt u₁ l n s i).raw=values ps (u₁.raw l) n s := by
  exact funext fun y => projected _ _ _ l.L l.bd ((u₁.annulus n).bounds (u₁.small n) ((ps n).within i)) _ y

def limit1 (m₁ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s) := clipped (recoveredX m₁ Y₁ Y₂ s)
def limit2 (m₁ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s) := clipped (recoveredY m₁ Y₁ Y₂ s)
def limitRoot (m₁ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s) :=
  magnitude (limit1 m₁ Y₁ Y₂ s) (limit2 m₁ Y₁ Y₂ s)

theorem Profile.paired (v₁ : Profile u₁ P τ m₁ Y₁ Y₂)
    (i : s∈Icc 0 1) (k : ∀ n,r₁ n∈Icc 0 1)
    (l : Tendsto r₁ atTop (𝓝 s)) (d : ∀ n,(ps n).loss ((ps n).phys (r₁ n))≤D) :
    Paired (fun n => frameAt u₁ first n (r₁ n) (k n))
      (fun n => frameAt u₁ second n (r₁ n) (k n)) (m₁ s)
      (limitRoot m₁ Y₁ Y₂ s) (limit1 m₁ Y₁ Y₂ s) (limit2 m₁ Y₁ Y₂ s) := by
  obtain ⟨_,v,g⟩ := stress_at_moving_times u₁.high (u₁.co first) (u₁.co second)
    u₁.enough k d v₁.one v₁.two i l v₁.clock u₁.pair
  have mh := v₁.clock.ac.continuousOn
  rw [uIcc_of_le zero_le_one] at mh
  have y := (v₁.clock.masses u₁.high).tendsto_comp (mh s i)
    (tendsto_nhdsWithin_iff.mpr ⟨l,Eventually.of_forall k⟩)
  refine make_pair (D:=D) (W₁:=recoveredX m₁ Y₁ Y₂ s) (W₂:=recoveredY m₁ Y₁ Y₂ s)
    u₁.rotor u₁.inverse u₁.little ?_ ?_ (fun n => frame_aligned u₁ n _ (k n))
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · exact y.congr' (Eventually.of_forall fun n => (regularized (ps n) ((ps n).within (k n)).1).symm)
  · intro n
    rw [frame_cost]
    exact d n
  · simp only [frame_raw]
    exact v
  · simp only [frame_raw]
    exact g
end Geometry
end Label
end Material
end Recovery

end

/-! ## Continuity of force and normal data in the clock -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

namespace Geometry
variable (r₀ : PeriodicRegularPosition) (k₀ : 0<K)

open Oscillation.Rotor Planar Average
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
variable {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {r₁ : ℕ → ℝ}

def movingFrame (u₁ : Batch ps c C) (l : Projection) (n : ℕ) (s : ℝ) :=
  frameAt u₁ l n (trim s) (trim_mem s)

variable (u₁ : Batch ps c C) (l : Projection)

theorem read_moving (n) {H : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry H)) :
    Continuous (fun z : ℝ × ℝ =>
      (path (u₁.smooth n)).read H ((ps n).phys (trim z.1)) z.2) := by
  have v : Continuous (fun t => (ps n).phys (trim t)) :=
    (ps n).lipschitz.1.continuousOn.comp_continuous trim_ct trim_mem
  exact ((path (u₁.smooth n)).read_ct h).comp ((v.comp continuous_fst).prodMk continuous_snd)

theorem moving_f_ct (n) :
    Continuous (fun z : ℝ × ℝ => (movingFrame u₁ l n z.1).f z.2) :=
  read_moving u₁ n (H:=fun t => (dataAt (ps n) t).f) (Cubic.joint (u₁.smooth n) l).cf

theorem moving_u_ct (n) :
    Continuous (fun z : ℝ × ℝ => (movingFrame u₁ l n z.1).u z.2) :=
  read_moving u₁ n (H:=fun t => (dataAt (ps n) t).u) (Cubic.joint (u₁.smooth n) l).cu

theorem moving_N_ct (n) :
    Continuous (fun z : ℝ × ℝ => (movingFrame u₁ l n z.1).N z.2) := by
  apply read_moving u₁ n (H:=fun t => (lane (ps n) l t).N)
  apply (u₁.smooth n).continuous (fun γ x => l.L (normal γ x))
  intro I d
  exact l.L.continuous.comp_continuousOn d.normal_joint_smooth.continuousOn

theorem moving_g_ct (n) :
    Continuous (fun z : ℝ × ℝ => (movingFrame u₁ l n z.1).g z.2) := by
  let F := movingFrame u₁ l n
  let e := scale (k₁ n)
  have v : Continuous (fun t => (ps n).phys (trim t)) :=
    (ps n).lipschitz.1.continuousOn.comp_continuous trim_ct trim_mem
  have a : Continuous (fun z : ℝ × ℝ => sampleMass (ps n) (trim z.1)) :=
    (path (u₁.smooth n)).cm.comp (v.comp continuous_fst)
  have b : Continuous (fun z : ℝ × ℝ => (F z.1).u z.2 ^2/2+e^2) :=
    (((moving_u_ct u₁ l n).pow 2).div_const 2).add continuous_const
  have k (z : ℝ × ℝ) : (F z.1).u z.2 ^2/2+e^2≠0 := by
    have h : 0<e := (F z.1).scale
    positivity
  convert! a.div b k using 1
  funext z
  exact (eq_div_iff (k z)).mpr ((F z.1).density z.2)
end Geometry
end Label
end Material
end Recovery

end

/-! ## Dissipation tested on the material frames -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

namespace Geometry
variable (r₀ : PeriodicRegularPosition) (k₀ : 0<K)

open Oscillation.Rotor Planar Average
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
variable {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {r₁ : ℕ → ℝ}

def workTest (u₁ : Batch ps c C) (f g q : ℝ → ℝ) (n : ℕ) (s : ℝ) :=
  dualTest (movingFrame u₁ first n s) (movingFrame u₁ second n s) f g q
def workLimit (m₁ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (f g q : ℝ → ℝ) (s : ℝ) :=
  dualValue (m₁ s) (limitRoot m₁ Y₁ Y₂ s) (limit1 m₁ Y₁ Y₂ s) (limit2 m₁ Y₁ Y₂ s) f g q
def lossTest (u₁ : Batch ps c C) (q : ℝ → ℝ) (n : ℕ) (s : ℝ) :=
  let a := movingFrame u₁ first n s
  pair q (fun x => a.g x*a.f x^2)

theorem ct_pair (a : Continuous q) {F : ℝ → ℝ → ℝ}
    (h : Continuous (Function.uncurry F)) :
    Continuous (fun s => pair q (F s)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun s x => q x*F s x) ((a.comp continuous_snd).mul h) _ _

theorem workTest_ct (u₁ : Batch ps c C) (a : Continuous f) (b : Continuous g)
    (j : Continuous q) (n) : Continuous (workTest u₁ f g q n) := by
  let y := movingFrame u₁ first n
  let z := movingFrame u₁ second n
  have d : Continuous (fun t : ℝ × ℝ => normalTest (y t.1) (z t.1) f g t.2) :=
    ((a.comp continuous_snd).mul (moving_N_ct u₁ first n)).add
      ((b.comp continuous_snd).mul (moving_N_ct u₁ second n))
  have r := moving_g_ct u₁ first n
  have s := moving_f_ct u₁ first n
  exact (continuous_const.mul (ct_pair j
    (F:=fun t x => (y t).g x*(y t).f x*normalTest (y t) (z t) f g x) ((r.mul s).mul d))).sub
      (ct_pair j (F:=fun t x => (y t).g x*normalTest (y t) (z t) f g x^2) (r.mul (d.pow 2)))

theorem lossTest_ct (u₁ : Batch ps c C) (j : Continuous q) (n) :
    Continuous (lossTest u₁ q n) :=
  ct_pair j (F:=fun t x =>
    (movingFrame u₁ first n t).g x*(movingFrame u₁ first n t).f x^2)
    ((moving_g_ct u₁ first n).mul ((moving_f_ct u₁ first n).pow 2))

theorem work_le (u₁ : Batch ps c C) (a : Continuous f) (b : Continuous g)
    (j : Continuous q) (l : ∀ x∈Icc 0 1,0≤q x) (n s) :
    workTest u₁ f g q n s≤lossTest u₁ q n s :=
  dual_bound _ _ a b j l

theorem Profile.work (v₁ : Profile u₁ P τ m₁ Y₁ Y₂)
    (a : ContDiff ℝ 1 f) (b : ContDiff ℝ 1 g) (j : ContDiff ℝ 1 q)
    (l : Tendsto (fun n => trim (r₁ n)) atTop (𝓝 s))
    (d : ∀ n,(ps n).loss ((ps n).phys (trim (r₁ n)))≤D) :
    Tendsto (fun n => workTest u₁ f g q n (r₁ n)) atTop (𝓝 (workLimit m₁ Y₁ Y₂ f g q s)) :=
  (v₁.paired (isClosed_Icc.mem_of_tendsto l (Eventually.of_forall fun _ => trim_mem _))
    (fun _ => trim_mem _) l d).dual a b j
end Geometry
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.frame_aligned
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.frame_cost
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.frame_raw
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Profile.paired
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.read_moving
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.moving_f_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.moving_u_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.moving_N_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.moving_g_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.ct_pair
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.workTest_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.lossTest_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.work_le
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Profile.work
