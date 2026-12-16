import Migration.AssemblyFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Parametric GeometricRate Flow ProjectedAngle
open Panel Evolution HeightWeight HeatBudget ExactInitial.Packed


/-- Data needed to perturb a finite native orbit, without its approximate path. -/
def Carrier (γ : ℝ → ℂ) (r : ℝ) : Prop :=
  ∃ h θ, 0<h ∧ PhasePath h θ ∧
    (∀ x, HasDerivAt γ ((r:ℂ)*direction (θ 0 x)) x) ∧
    ∀ x, (nativeX (γ 0) r θ h x).im < 0

theorem from_complete {γ : ℝ → ℂ} {r T : ℝ} {f : ℝ → ℝ}
    {X : ℝ → ℝ → ℂ} {A : ℝ → ℝ → ℝ}
    (p : CompleteOrbit γ r f X A)
    (pg : Function.Periodic γ period) (hr : 0 < r)
    (pf : Function.Periodic f period) (sf : ContDiff ℝ ∞ f)
    (vel : ∀ x, HasDerivAt γ ((r:ℂ) * direction (f x)) x) (ht : 0<T)
    (low : ∀ x, (X T x).im < 0) : Carrier γ r := by
  have cl : ClosedAngle r f := by
    have c : Continuous (fun x => (r:ℂ) * direction (f x)) :=
      continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp sf.continuous).mul continuous_const))
    unfold ClosedAngle
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => vel x)
      (c.intervalIntegrable ..)]
    exact sub_eq_zero.mpr (by simpa only [zero_add] using pg 0)
  obtain ⟨k,θ,hk,path,start,reach⟩ := launch_to_time pf sf hr cl ht
  have kp : 0 < k := (path.clock_strict hr).lt_iff_lt.mp (by rwa [runTime_zero,reach])
  have same := p.realize kp path start k ⟨hk,le_rfl⟩
  rw [reach] at same
  exact ⟨k,θ,kp,path,by rw [start];exact vel,by rw [←same];exact low⟩

theorem regain (D : Panel) (low : ∀ x, (D.seen D.S x).im < 0) :
    Carrier (D.Y D.S ∘ D.run.L D.S) (D.run.r D.S) := by
  have p := D.run.data
  have c := from_complete (D.run.flows.orbits D.S)
    (p.periodic_curve D.S) (p.pos D.S) (p.periodic_phase D.S)
    (p.phase.comp (contDiff_const.prodMk contDiff_id))
    (p.velocity D.S) (D.positive D.S ⟨D.size,le_rfl⟩) low
  rw [D.same D.final_mem] at c
  exact c

theorem recover {P : ℕ → Panel} {k : ℕ → ℝ} (h : MirrorPath P k)
    (ends : Ends P 453) : ∀ x, ((P 453).seen (P 453).S x).im < 0 := by
  have p := h.plan
  have imp := p.improves_value h.wide h.data h.source h.affordable h.projection
  have tubes := p.tested_tubes (h.data.gate p h.positive) (p.upgrade h.wide.scales imp)
  have segments (j : ℕ) (hj : j ≤ 453) :
      Segment ((P j).seen 0) ((P j).seen (P j).S) (allowance j) := by
    have z := p.paid j hj
    have g := growth P k (j:=j) p.zero
      (fun _ hi => p.clocks _ (hi.trans hj)) (fun _ hi => p.joins _ (hi.trans_le hj)) (tubes j hj)
    exact (P j).rms z.1 g z.2.1 z.2.2
  have seg := Segment.chain (Y := fun i => (P i).seen 0)
    (Z := fun i => (P i).seen (P i).S) segments
    (fun i hi => le_of_eq (congrArg (moment 320000) (h.joins i hi).agree.symm))
  obtain ⟨c,pr,un,len,hi⟩ := (P 0).first h.zero ends.radius ends.finish
  exact fun x => (seg.below c pr un len hi (full_allowance.le.trans (by norm_num)) x).trans
    (by norm_num)

theorem launch {P : ℕ → Panel} {k : ℕ → ℝ} {a : ℝ}
    (h : Target.Path P k a) (g : Seed.Root a) : Carrier (Seed.curve27 a) 8 := by
  have m := regain (P 453) (recover h.toMirrorPath (h.arrives.ends g))
  have v := (P 453).run.data.equal_speed (P 453).S 0
  rw [Function.comp_apply,(P 453).same (P 453).final_mem] at v
  rw [g.label h.phase,h.arrives.launch_eq,Function.comp_id] at m v
  rw [g.regular] at v
  rwa [←v] at m

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.from_complete
#print axioms MigrationGeometry.RestartDuhamel.Charge.regain
#print axioms MigrationGeometry.RestartDuhamel.Charge.recover
#print axioms MigrationGeometry.RestartDuhamel.Charge.launch
