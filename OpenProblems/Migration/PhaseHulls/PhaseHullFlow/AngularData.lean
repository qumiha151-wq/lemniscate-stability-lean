import PhaseHullFlow.StressRange

/-! # The middle-third slice and the stated angular energy bound -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

open Detector

open Disk Oscillation.Rotor
namespace Radius
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

def sharp (z : Slice P) (d M : ℝ) := ∀ x∈Icc (0:ℝ) P,z.u x^4∈Icc d M

theorem closed_range (p : 0<P) (z : ContinuousOn f (Icc 0 P))
    (q : ∀ᵐ x ∂volume.restrict (Ioc 0 P), f x∈Icc d M) : ∀ x∈Icc (0:ℝ) P,f x∈Icc d M := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at q
  have g : f =ᵐ[volume.restrict (Icc 0 P)] (fun x => max d (f x)) :=
    q.mono fun x h => (max_eq_right h.1).symm
  have l : f =ᵐ[volume.restrict (Icc 0 P)] (fun x => min M (f x)) :=
    q.mono fun x h => (min_eq_right h.2).symm
  intro x i
  exact ⟨le_max_left d (f x) |>.trans_eq
    (Measure.eqOn_Icc_of_ae_eq volume p.ne g z (continuousOn_const.sup z) i).symm,
    (Measure.eqOn_Icc_of_ae_eq volume p.ne l z (continuousOn_const.inf z) i).trans_le
      (min_le_left _ _)⟩

theorem upgrade (mtn : Motion a b β G D N Z X Y) (h : Regular a b G D Z X Y)
    (u : ∀ᵐ t,t∈Ioo a b → band Z d M t) (l : t∈G) : sharp (Z t) d M := by
  have j := Ioo_subset_Icc_self (mtn.clock.good l)
  let S := G ∩ {s | band Z d M s}
  have z : Clock a b S D N := ⟨mtn.clock.span,fun _ i => mtn.clock.good i.1,
    (mtn.clock.full.and u).mono fun _ i k => ⟨i.1 k,i.2 k⟩,mtn.clock.pos,mtn.clock.finite,
    mtn.clock.primitive⟩
  obtain ⟨d₀,e⟩ := mtn.strong h
  obtain ⟨s,i,k⟩ := mem_closure_iff_seq_limit.mp (z.dense j)
  obtain ⟨σ,m,f⟩ := d₀.extract mtn.clock (fun s => (Z s).tangent_cont (Z s).ax)
    (fun n => (i n).1) j k
  obtain ⟨τ,n,g⟩ := e.extract mtn.clock (fun s => (Z s).tangent_cont (Z s).ay)
    (fun n => (i (σ n)).1) j (k.comp m.tendsto_atTop)
  have p := (Z t).period
  apply closed_range p
  · rw [←uIcc_of_le p.le]
    exact (Z t).au.cont.pow 4
  filter_upwards [f,g,ae_restrict_of_ae (mtn.tx t l),ae_restrict_of_ae (mtn.ty t l),
    ae_restrict_mem measurableSet_Ioc] with x f₁ g₁ x₁ x₂ y
  have o : x∈uIoc 0 P := by rwa [uIoc_of_le p.le]
  have q := (((f₁.comp n.tendsto_atTop).pow 2).add (g₁.pow 2)).sqrt
  simp only [Function.comp_apply,x₁ o,x₂ o] at q
  change Tendsto (fun m => Time.radius (TX Z (s (σ (τ m))) x) (TY Z (s (σ (τ m))) x))
    atTop (𝓝 (Time.radius ((Z t).tangent (Z t).x x) ((Z t).tangent (Z t).y x))) at q
  simp only [TX,TY,rad_tangent] at q
  have w := (q.inv₀ (one_div_ne_zero (pow_ne_zero 2 ((Z t).positive x).ne'))).pow 2
  simp only [one_div,inv_inv,←pow_mul] at w
  exact isClosed_Icc.mem_of_tendsto w (Eventually.of_forall fun n => (i (σ (τ n))).2 x)
end Radius

end

/-! ## Bounds for the phase mass and angular energy -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

open Detector

open Disk Oscillation.Rotor
namespace Radius
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

def turn (z : Slice P) := ∫ x in 0..P,z.angleD x

def costAt (d : ℝ) := d^2*√d

theorem sharp.speed (e : sharp z d M) (i : x∈Icc 0 P) :
    z.u x^2∈Icc (√d) (√M) := by
  have l := e x i
  rw [show 4=2*2 by decide,pow_mul] at l
  exact ⟨Real.sqrt_le_iff.mpr ⟨sq_nonneg _,l.1⟩,Real.le_sqrt_of_sq_le l.2⟩

theorem sharp.lower (e : sharp z d M) (i : x∈Icc 0 P) :
    1/√M ≤ 1/z.u x^2 :=
  one_div_le_one_div_of_le (sq_pos_of_pos (z.positive x)) (e.speed i).2

theorem sharp.mass (e : sharp z d M) (p : 0<d) (k : P≤periodAt M) :
    z.mass≤mean*M^2 := by
  have l : 0<M := p.trans_le ((e 0 ⟨le_rfl,z.period.le⟩).1.trans (e 0 ⟨le_rfl,z.period.le⟩).2)
  have m := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun x => z.u x^2) z.period.le (g:=fun _ => √M)
    (z.au.cont.pow 2).intervalIntegrable intervalIntegrable_const (fun _ i => (e.speed i).2)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at m
  refine m.trans ((mul_le_mul_of_nonneg_right k (Real.sqrt_nonneg _)).trans_eq ?_)
  unfold periodAt
  linear_combination mean*M*Real.sq_sqrt l.le

theorem sharp.angular (e : sharp z d M) (p : 0<d) :
    costAt d*turn z ≤ z.diss := by
  unfold turn Slice.diss
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on z.period.le (z.angle_fin.const_mul _) z.bend_fin
  intro x i
  have y := mul_le_mul (pow_le_pow_left₀ p.le (e x i).1 2) (e.speed i).1
    (Real.sqrt_nonneg d) (sq_nonneg _)
  rw [←pow_mul,←pow_add] at y
  exact (mul_le_mul_of_nonneg_right y (z.angleD_nonneg _)).trans
    (le_add_of_nonneg_left (by positivity))
end Radius

end

/-! ## Choosing a regular slice of small angular cost in the middle third -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

open Detector

open Disk Oscillation.Rotor
namespace Radius
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

def allowanceTurn (d M T : ℝ) := M^2/(costAt d*T)

theorem choose_middle (p : 0<d) (u : 0<T) (l : P≤periodAt M)
    (q : Clock (T/3) (2*T/3) G D N)
    (h : Trace (T/3) (2*T/3) G (fun t => (Z t).mass) (fun t => -3*mean*(Z t).diss) f)
    (i : ∀ t∈G,sharp (Z t) d M) : ∃ t∈G,turn (Z t)≤allowanceTurn d M T := by
  have m := cycle.mean_pos
  have b : 0<costAt d := by unfold costAt;positivity
  have c : ContinuousOn f (Icc (T/3) (2*T/3)) := by
    simpa only [uIcc_of_le q.span.le] using h.1.continuousOn
  have r : Icc (T/3) (2*T/3) ⊆ f ⁻¹' Icc 0 (mean*M^2) := by
    have y : G⊆ Icc (T/3) (2*T/3) ∩ (f ⁻¹' Icc 0 (mean*M^2)) := by
      intro t j
      refine ⟨Ioo_subset_Icc_self (q.good j),?_⟩
      rw [mem_preimage,h.2.1 j]
      exact ⟨(Z t).mass_pos.le,(i _ j).mass p l⟩
    exact (q.dense.trans (closure_minimal y (c.preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Icc))).trans inter_subset_right
  by_contra! bad
  let g := fun t => -f t-(3*mean*(M^2/T))*t
  have y : StrictMonoOn g (Icc (T/3) (2*T/3)) := by
    have e : ContDiff ℝ 1 (fun t : ℝ => 3*mean*(M^2/T)*t) := contDiff_const.mul contDiff_id
    apply strict_of_deriv (h.1.neg.sub e.contDiffOn.absolutelyContinuousOnInterval)
    filter_upwards [q.full,h.2.2] with t j v k
    have w := (div_lt_iff₀ (mul_pos b u)).mp (bad t (j k))
    have o : M^2/T<(Z t).diss := by
      rw [div_lt_iff₀ u]
      exact w.trans_le (by linarith only [mul_le_mul_of_nonneg_right ((i _ (j k)).angular p) u.le])
    have z := (v k).neg.sub ((hasDerivAt_id' t).const_mul (3*mean*(M^2/T)))
    rw [z.deriv]
    linarith only [mul_lt_mul_of_pos_left o m]
  have A := (show f (T/3)∈Icc 0 (mean*M^2) from r (left_mem_Icc.mpr q.span.le)).2
  have B := (show f (2*T/3)∈Icc 0 (mean*M^2) from r (right_mem_Icc.mpr q.span.le)).1
  have e := y (left_mem_Icc.mpr q.span.le) (right_mem_Icc.mpr q.span.le) q.span
  unfold g at e
  have w : M^2/T*T=M^2 := div_mul_cancel₀ _ u.ne'
  linarith only [A,B,e,congrArg (fun z => mean*z) w]
end Radius

end

/-! ## All angular inputs on the same regular rows -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

open Detector

open Disk Oscillation.Rotor
namespace Radius
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

variable (run : PhysicalPhase ps P K H τ m₁ ρ X Y W₁ W₂ Z)
    (f₀ : ∀ᵐ t,t∈Ioo 0 T → band Z d M t)
include run f₀

theorem at_day (i : t∈days 0 T K H τ m₁ ρ X Y Z) : sharp (Z t) d M := by
  obtain ⟨a,l,u⟩ := exists_between i.1.1
  obtain ⟨b,r,v⟩ := exists_between i.1.2
  have z := run.on_interval ⟨l,u.trans i.1.2⟩ ⟨i.1.1.trans r,v⟩ (u.trans r)
  exact upgrade z.motion z.tests (f₀.mono fun _ j w => j (Ioo_subset_Ioo l.le v.le w)) ⟨⟨u,r⟩,i.2⟩

theorem choose_day (p : 0<d) (l : P≤periodAt M) :
    ∃ t∈days 0 T K H τ m₁ ρ X Y Z,t∈Ioo (T/3) (2*T/3) ∧ turn (Z t)≤allowanceTurn d M T := by
  have v := run.select.scale.span
  have i : T/3∈Ioo 0 T := by constructor <;> linarith only [v]
  have j : 2*T/3∈Ioo 0 T := by constructor <;> linarith only [v]
  have y := run.on_interval i j (by linarith only [v])
  obtain ⟨_,u,_⟩ := y.motion.physical y.tests y.annulus y.bending y.length
  have k : days (T/3) (2*T/3) K H τ m₁ ρ X Y Z ⊆ days 0 T K H τ m₁ ρ X Y Z :=
    fun _ r => ⟨Ioo_subset_Ioo i.1.le j.2.le r.1,r.2⟩
  obtain ⟨t,b,h⟩ := choose_middle p v l y.motion.clock u (fun _ m => at_day run f₀ (k m))
  exact ⟨t,k b,b.1,h⟩
end Radius

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Radius.closed_range
#print axioms MigrationGeometry.PhaseHulls.Radius.upgrade
#print axioms MigrationGeometry.PhaseHulls.Radius.sharp.lower
#print axioms MigrationGeometry.PhaseHulls.Radius.sharp.mass
#print axioms MigrationGeometry.PhaseHulls.Radius.sharp.angular
#print axioms MigrationGeometry.PhaseHulls.Radius.choose_middle
#print axioms MigrationGeometry.PhaseHulls.Radius.at_day
#print axioms MigrationGeometry.PhaseHulls.Radius.choose_day
