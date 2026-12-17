import LengthGrowth.Scale.Forms

/-! Continuity of all the expressions and derivatives of the recovered vector. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Data
variable (q s t k : Data V)

structure Sound {X : Type*} [TopologicalSpace X] (r : X → Data V) : Prop where
  a : Continuous (fun x => (r x).A)
  b : Continuous (fun x => (r x).B)
  u : Continuous (fun x => (r x).U)
  c : Continuous (fun x => (r x).C)

structure Step (r : ℝ → Data V) (v : Data V) (x : ℝ) : Prop where
  a : HasDerivAt (fun y => (r y).A) v.A x
  b : HasDerivAt (fun y => (r y).B) v.B x
  u : HasDerivAt (fun y => (r y).U) v.U x
  c : HasDerivAt (fun y => (r y).C) v.C x

namespace Sound
variable {X : Type*} [TopologicalSpace X] {r s t k : X → Data V}
    (h : Sound r) (p : Sound s) (i : Sound t) (j : Sound k)
include h

theorem comp {Y : Type*} [TopologicalSpace Y] {f : Y → X} (hf : Continuous f) :
    Sound (fun y => r (f y)) := ⟨h.a.comp hf,h.b.comp hf,h.u.comp hf,h.c.comp hf⟩

theorem cn : Continuous (fun y => (r y).n) := continuous_const.max (h.b.norm.pow 2)
theorem ni : Continuous (fun y => (r y).n⁻¹) := h.cn.inv₀ (fun _ => (n_pos _).ne')
theorem z : Continuous (fun y => (r y).Z) :=
  h.ni.smul ((h.a.smul h.b).add (h.c.clm_apply h.b))

theorem cs : Continuous (fun y => (r y).σ) := (h.z.norm.pow 2).max (h.a.pow 2)
theorem cb : Continuous (fun y => (r y).b) := csχ.comp h.cs
theorem cg : Continuous (fun y => (r y).g) := h.cb.mul h.cs
theorem cc : Continuous (fun y => (r y).c) := (cχ.comp h.cs).add h.cg
theorem ch : Continuous (fun y => (r y).H) := h.cg.smul h.z

include p

theorem dz : Continuous (fun y => (r y).dz (s y)) :=
  h.ni.smul (((((p.a.smul h.b).add (h.a.smul p.b)).add (p.c.clm_apply h.b)).add
    (h.c.clm_apply p.b)).sub (((h.b.inner p.b).const_mul _).smul h.z))

theorem db : Continuous (fun y => (r y).db (s y)) :=
  ((cbχ.comp h.cs).const_mul _).mul (h.z.inner (h.dz p))

theorem dg : Continuous (fun y => (r y).dg (s y)) :=
  ((h.db p).mul h.cs).add (h.cb.mul ((h.z.inner (h.dz p)).const_mul _))

theorem dc : Continuous (fun y => (r y).dc (s y)) :=
  (h.cb.mul (h.z.inner (h.dz p))).add (h.dg p)

theorem dh : Continuous (fun y => (r y).dH (s y)) :=
  ((h.dg p).smul h.z).add (h.cg.smul (h.dz p))

theorem pair : Continuous (fun y => (r y).pair (s y)) :=
  (h.u.clm_apply h.z).inner (h.dz p)

theorem cor : Continuous (fun y => (r y).correction (s y)) := h.cb.mul (h.pair p)

theorem value : Continuous (fun y => (r y).I (s y)) :=
  ((h.cc.mul h.a).sub (h.ch.inner h.b)).add (h.cor p)

theorem flux {P : X → ℝ} {Q : X → V} (u : Continuous P) (v : Continuous Q) :
    Continuous (fun y => (r y).Φ (s y) (P y) (Q y)) :=
  ((h.cc.mul u).sub (h.ch.inner v)).add (h.cor p)

include i j

theorem mixed : Continuous (fun y => (r y).d2 (s y) (t y) (k y)) := by
  have q := (((((((j.a.smul h.b).add (p.a.smul i.b)).add (i.a.smul p.b)).add (h.a.smul j.b)).add
    (j.c.clm_apply h.b)).add (p.c.clm_apply i.b)).add (i.c.clm_apply p.b)).add (h.c.clm_apply j.b)
  exact h.ni.smul (((q.sub ((((p.b.inner i.b).add (h.b.inner j.b)).const_mul _).smul h.z)).sub
    (((h.b.inner p.b).const_mul _).smul (h.dz i))).sub
    (((h.b.inner i.b).const_mul _).smul (h.dz p)))

theorem dpair : Continuous (fun y => (r y).dpair (s y) (t y) (k y)) :=
  (((i.u.clm_apply h.z).add (h.u.clm_apply (h.dz i))).inner (h.dz p)).add
    ((h.u.clm_apply h.z).inner (h.mixed p i j))

theorem dcorr : Continuous (fun y => (r y).dcorr (s y) (t y) (k y)) :=
  ((h.db i).mul (h.pair p)).add (h.cb.mul (h.dpair p i j))

theorem di : Continuous (fun y => (r y).di (s y) (t y) (k y)) :=
  ((((h.dc i).mul h.a).add (h.cc.mul i.a)).sub
    (((h.dh i).inner h.b).add (h.ch.inner i.b))).add (h.dcorr p i j)

theorem dflux {P D : X → ℝ} {Q : X → V}
    (u : Continuous P) (v : Continuous Q) (d : Continuous D) :
    Continuous (fun y => (r y).dΦ (s y) (t y) (k y) (P y) (Q y) (D y)) :=
  ((((h.dc p).mul u).add (h.cc.mul (i.a.add d))).sub
    (((h.dh p).inner v).add (h.ch.inner i.b))).add (h.dcorr i p j)

end Sound
end Data

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem ratio_vec {f : ℝ → V} {n : ℝ → ℝ} {v : V} {d x : ℝ}
    (hn : HasDerivAt n d x) (hf : HasDerivAt f v x) (nz : n x ≠ 0) :
    HasDerivAt (fun y => (n y)⁻¹ • f y)
      ((n x)⁻¹ • (v - d • ((n x)⁻¹ • f x))) x := by
  apply ((hn.inv nz).smul hf).congr_deriv
  simp only [div_eq_mul_inv,← inv_pow]
  module

namespace Data.Step
variable {r s : ℝ → Data V} {t k : Data V} {x : ℝ} (h : Step r t x)
include h

theorem dn (low : 1/2 < ‖(r x).B‖) :
    HasDerivAt (fun y => (r y).n) (2*⟪(r x).B,t.B⟫) x := by
  apply h.b.norm_sq.congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt h.b.continuousAt.norm low] with y hy
  exact (r y).n_eq hy

theorem z (low : 1/2 < ‖(r x).B‖) :
    HasDerivAt (fun y => (r y).Z) ((r x).dz t) x := by
  apply (ratio_vec (f:=fun y => (r y).A • (r y).B+(r y).C (r y).B)
    (h.dn low) ((h.a.smul h.b).add (h.c.clm_apply h.b))
    (r x).n_pos.ne').congr_deriv
  unfold dz lin Z
  module

theorem dz (i : Step s k x) (low : 1/2 < ‖(r x).B‖) :
    HasDerivAt (fun y => (r y).dz (s y)) ((r x).d2 (s x) t k) x := by
  have m := ((((i.a.smul h.b).add (h.a.smul i.b)).add (i.c.clm_apply h.b)).add
      (h.c.clm_apply i.b)).sub (((h.b.inner ℝ i.b).const_mul 2).smul (h.z low))
  apply (ratio_vec (f:=fun y => (r y).lin (s y)) (h.dn low) m (r x).n_pos.ne').congr_deriv
  rw [real_inner_comm (s x).B t.B]
  unfold d2 Data.dz
  module

end Data.Step

end

end LengthGrowth.Scale
