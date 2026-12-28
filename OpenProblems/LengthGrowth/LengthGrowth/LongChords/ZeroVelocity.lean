import LengthGrowth.LongChords.ZeroTraction

/-! # The projected velocity without a stress floor -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T D r z : ℝ} {p : Flow T K M}

open Complex (I)
namespace Angular
open Oscillation.Rotor.Moments Testing Label.ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Cohort ps c}
  {B : ℝ} {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

open Equation Average Oscillation.Rotor
variable {A₁ : Mark → ℝ} {f g W₁ W₂ : ℝ → ℝ}
variable {J : Projection} {Y U : ℝ → ℝ → ℝ}

theorem power_limit (v₁ : Limit u₁ τ m₁ Y₁ Y₂) (h : Continuous φ) (l : Periodic φ)
    (j : AxisChoice J U (fieldX m₁ Y₁ Y₂) (fieldY m₁ Y₁ Y₂)) (i : s∈Icc 0 1)
    (d : ∀ n,(ps n).loss ((ps n).phys s)≤D) :
    Tendsto (fun n => power u₁ J φ n s) atTop (𝓝 (workAt m₁ Y₁ Y₂ U φ s)) := by
  have a : Visit u₁ τ m₁ Y₁ Y₂ (fun _ => s) s D :=
    ⟨v₁,i,fun _ => i,tendsto_const_nhds,d⟩
  let w (n) := frameAt u₁ first n s i
  let z (n) := frameAt u₁ second n s i
  have r (n) : (w n).Aligned (z n) := agree _ _ _ ((u₁.base n).bounds (u₁.small n) ((ps n).within i)) _
  have k (n) : (w n).cost≤D := (frame_cost u₁ n s i).trans_le (d n)
  have p : Slow (fun n => (w n).raw) (fieldX m₁ Y₁ Y₂ s) := by
    refine ⟨fun n => (w n).craw,a.convergence.1.ct,?_⟩
    rw [show (fun n => (w n).raw)=atSlice (u₁.W first) (fun _ => s) from
      funext fun n => (slice (u₁.smooth n) (u₁.base n) (u₁.small n) first ((ps n).within i)).raw.symm]
    exact a.convergence.1.conv.tendstoUniformlyOn
  have q : Slow (fun n => (z n).raw) (fieldY m₁ Y₁ Y₂ s) := by
    refine ⟨fun n => (z n).craw,a.convergence.2.ct,?_⟩
    rw [show (fun n => (z n).raw)=atSlice (u₁.W second) (fun _ => s) from
      funext fun n => (slice (u₁.smooth n) (u₁.base n) (u₁.small n) second ((ps n).within i)).raw.symm]
    exact a.convergence.2.conv.tendstoUniformlyOn
  have y : Slow (fun n => (w n).root) (amplitude (fieldX m₁ Y₁ Y₂ s) (fieldY m₁ Y₁ Y₂ s)) := by
    rw [show (fun n => (w n).root)=(fun n x => √(√((w n).raw x^2+(z n).raw x^2))) by
      funext n x;rw [Axis.root,←(r n).square];rfl]
    exact ((p.pow 2).add (q.pow 2)).sqrt.sqrt
  have u := (fixed h).mul (y.pow 2)
  simp only [power_eq u₁ J h l _ _ i,workAt]
  rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact traction_limit p a.ac.1 k u
  exact traction_limit q a.ac.2 (fun n => k n) u

theorem power_clipped (v₁ : Limit u₁ τ m₁ Y₁ Y₂) (h : Continuous φ) (l : Periodic φ)
    (j : AxisChoice J U (fieldX m₁ Y₁ Y₂) (fieldY m₁ Y₁ Y₂)) (b : 0≤B) :
    Integrable (fun s => truncate B (workAt m₁ Y₁ Y₂ U φ s)*deriv τ s) clockVol ∧
    ∀ S : Set ℝ,MeasurableSet S →
      Tendsto (fun n => ∫ s in S,truncate B (power u₁ J φ n (trim s))*weights ps n s ∂clockVol)
        atTop (𝓝 (∫ s in S,truncate B (workAt m₁ Y₁ Y₂ U φ s)*deriv τ s ∂clockVol)) := by
  apply v₁.clocks.pass (Z₀:=fun n s => truncate B (power u₁ J φ n (trim s)))
    (V₀:=fun t => truncate B (workAt m₁ Y₁ Y₂ U φ t)) (C:=B) _
    (fun n => (truncate_ct _).comp ((power_ct u₁ J h n).comp_continuous trim_ct trim_mem))
  refine ⟨fun n t => (ps n).speed_bounds (trim t),fun _ _ => truncate_size b _,?_⟩
  intro t r d k o e
  have w := power_limit (v₁.sub o) h l j (trim_mem t)
    (fun n => (ps (k n)).loss_bound d (e n))
  exact ((truncate_ct B).tendsto _).comp w

theorem projected {J : Projection} {Y : ℝ → ℝ → ℝ}
    (v₁ : Limit u₁ τ m₁ Y₁ Y₂) (h : Continuous φ) (l : Periodic φ)
    (j : AxisChoice J Y (fieldX m₁ Y₁ Y₂) (fieldY m₁ Y₁ Y₂)) :
    Passage (test u₁ (torque J) φ) (fun t => workAt m₁ Y₁ Y₂ Y φ t*deriv τ t) := by
  obtain ⟨B,b⟩ := power_bound u₁ J h l
  apply (remove_truncation (power_ct u₁ J h) b
    (fun r => power_clipped v₁ h l j (Nat.cast_nonneg r))).congr _ (EventuallyEq.rfl)
  intro n t _
  exact div_mul_cancel₀ _ (alpha_positive (ps n) t).ne'

end Angular

end

/-! ## Uniform mass and vanishing correction coefficients -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T D r z : ℝ} {p : Flow T K M}

open Complex (I)
namespace Angular
open Oscillation.Rotor.Moments Testing Label.ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Cohort ps c}
  {B : ℝ} {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

open Equation Average Oscillation.Rotor
variable {A₁ : Mark → ℝ} {f g W₁ W₂ : ℝ → ℝ}
variable {J : Projection} {Y U : ℝ → ℝ → ℝ}

theorem mass_reads (_u₁ : Cohort ps c) (n) (i : s∈Icc 0 1) :
    sampleMass (ps n) s=(ps n).mass s :=
  regularized _ ((ps n).within i).1

theorem positive_mass (v₁ : Limit u₁ τ m₁ Y₁ Y₂) (i : s∈unitSeg) : c≤m₁ s :=
  ge_of_tendsto (v₁.clocks.energy.tendsto_at i)
    (Eventually.of_forall fun n => (u₁.base n).low _ ((ps n).within i))

theorem mass_limit_pos (v₁ : Limit u₁ τ m₁ Y₁ Y₂) (i : s∈unitSeg) : 0<m₁ s :=
  (u₁.base 0).pos.trans_le (positive_mass v₁ i)

theorem inverse_limit (v₁ : Limit u₁ τ m₁ Y₁ Y₂) :
    Coefficient (invMass ps) (fun t => 1/m₁ t) := by
  refine ⟨?_,continuousOn_const.div v₁.mu_ct (fun _ i => (mass_limit_pos v₁ i).ne'),?_,?_⟩
  · intro n
    have h : ContinuousOn (sampleMass (ps n)) (Icc 0 1) :=
      (path (u₁.smooth n)).cm.comp_continuousOn (ps n).lipschitz.1.continuousOn
    exact continuousOn_const.div h (fun t i => (frameAt u₁ first n t i).mass.ne')
  · refine ⟨limitSize c M,zero_le_one.trans
      (frameAt u₁ first 0 0 (left_mem_Icc.mpr zero_le_one)).large,fun n t i => ?_⟩
    let w := frameAt u₁ first n t i
    rw [invMass,abs_of_pos (one_div_pos.mpr w.mass)]
    exact w.lower
  intro t i
  have d := v₁.masses.tendsto_at i
  exact (tendsto_const_nhds.div d (mass_limit_pos v₁ i).ne').congr'
    (Eventually.of_forall fun n => by simp only [invMass,mass_reads u₁ n i,Pi.div_apply])

theorem epsilon_limit (u₁ : Cohort ps c) : Coefficient (eps k₁) (fun _ => 0) := by
  refine ⟨fun _ => continuousOn_const,continuousOn_const,⟨1,zero_le_one,fun n t k => ?_⟩,
    fun _ _ => u₁.little⟩
  let w := frameAt u₁ first n t k
  rw [eps,abs_of_pos w.scale]
  exact w.small

theorem limit_test (u₁ : Cohort ps c) (a : Continuous A₁) (p : Continuous φ)
    (r : Periodic φ) : Limited (test u₁ A₁ φ) := by
  obtain ⟨K,i,d⟩ := mark_bound a 0 M
  obtain ⟨L,o,z⟩ := phi_bound p r
  have j := normK_pos T M
  refine ⟨normK T M*(K*L),by positivity,fun n t y => ?_⟩
  have h (x) (k : x∈ForceTest.box 0 M) (s) : |A₁ x*φ s|≤K*L := by
    rw [abs_mul]
    exact mul_le_mul (d _ k) (z s) (abs_nonneg _) (by linarith)
  apply (test_bound u₁ a p (by positivity) h n y).trans
  exact mul_le_mul_of_nonneg_right (norm_le _ _) (by positivity)

theorem small_test (u₁ : Cohort ps c) (a : Continuous A₁) (p : Continuous φ)
    (r : Periodic φ) :
    Transfer (fun n t => scale (k₁ n)*test u₁ A₁ φ n t) (fun _ => 0) :=
  negl_mul (test_ing u₁ a p) (limit_test u₁ a p r) (epsilon_limit u₁)

theorem small_sq (u₁ : Cohort ps c) (a : Continuous A₁) (p : Continuous φ)
    (r : Periodic φ) :
    Transfer (fun n t => scale (k₁ n)^2*test u₁ A₁ φ n t) (fun _ => 0) := by
  apply ((small_test u₁ a p r).multiply (epsilon_limit u₁)).congr
  · intro n t _
    rw [eps,pow_two,mul_assoc]
  exact Eventually.of_forall fun _ => mul_zero _

def residualWork (m₁ τ : ℝ → ℝ) (Y₁ Y₂ Y : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (t) :=
  -3*mean*deriv τ t/m₁ t*workAt m₁ Y₁ Y₂ Y φ t

end Angular

end

/-! ## Weak passage of the regular part of the velocity -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T D r z : ℝ} {p : Flow T K M}

open Complex (I)
namespace Angular
open Oscillation.Rotor.Moments Testing Label.ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Cohort ps c}
  {B : ℝ} {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

open Equation Average Oscillation.Rotor
variable {A₁ : Mark → ℝ} {f g W₁ W₂ : ℝ → ℝ}
variable {J : Projection} {Y U : ℝ → ℝ → ℝ}

def film (u₁ : Cohort ps c) (J : Projection) (n s k) (A₁ : Mark → ℝ) :=
  weighted (frameAt u₁ J n s k) (A₁ ∘ stamped u₁ n s)

theorem film_ct (u₁ : Cohort ps c) (J : Projection) (n s k) (a : Continuous A₁) :
    Continuous (film u₁ J n s k A₁) :=
  weighted_ct _ (a.comp (stamped_ct _ _ _))

theorem velocity_zero (u₁ : Cohort ps c) (J : Projection) (n s k)
    (h : Continuous φ) (l : Periodic φ) :
    (ps n).alpha s*pair φ (frameAt u₁ J n s k).U₀ =
      -(test u₁ (defect J) φ n s + 3*mean*test u₁ (torque J) φ n s +
        scale (k₁ n)^2*test u₁ (normalMark J) φ n s)/sampleMass (ps n) s := by
  let w := frameAt u₁ J n s k
  let F := film u₁ J n s k
  let r := scale (k₁ n)
  let m := sampleMass (ps n) s
  have p : w.U₀=fun x => (-1/m)*((F (defect J) x+3*mean*F (torque J) x)+r^2*F (normalMark J) x) := by
    funext x
    simp only [F,film,weighted,Function.comp_apply,defect_mark u₁ J n s k,torque_mark u₁ J n s k]
    change -(w.g x*((3*w.energy x+r^2)*w.N x+2*w.p x*w.T x)*w.f x)/m=
      (-1/m)*((w.g x*w.f x*(3*w.energy x*w.N x+2*w.p x*w.T x-3*mean*(w.root x^2*w.N x))+
        3*mean*(w.g x*w.f x*(w.root x^2*w.N x)))+r^2*(w.g x*w.f x*w.N x))
    ring
  have e := film_ct u₁ J n s k (defect_ct J)
  have b := continuous_const (y:=3*mean) |>.mul (film_ct u₁ J n s k (torque_ct J))
  have d := continuous_const (y:=r^2) |>.mul (film_ct u₁ J n s k (normal_ct J))
  erw [p,scaled,pair_add h (e.add b) d,pair_add h e b,scaled,scaled,
    read_test u₁ J (defect_ct J) h l n s k,read_test u₁ J (torque_ct J) h l n s k,
    read_test u₁ J (normal_ct J) h l n s k]
  unfold film r m
  ring

def finiteR (u₁ : Cohort ps c) (J : Projection) (n : ℕ) (s x : ℝ) :=
  if i : s∈unitSeg then (ps n).alpha s*(frameAt u₁ J n s i).U₀ x else 0

theorem finite_eq (u₁ : Cohort ps c) (J : Projection) (n) (i : s∈unitSeg) :
    finiteR u₁ J n s=fun x => (ps n).alpha s*(frameAt u₁ J n s i).U₀ x := by
  funext x
  rw [finiteR,dif_pos i]

theorem regular_passage (v₁ : Limit u₁ τ m₁ Y₁ Y₂) (h : Continuous φ) (l : Periodic φ)
    (j : AxisChoice J Y (fieldX m₁ Y₁ Y₂) (fieldY m₁ Y₁ Y₂)) :
    Transfer (fun n t => pair φ (finiteR u₁ J n t)) (residualWork m₁ τ Y₁ Y₂ Y φ) := by
  have a : Transfer (test u₁ (defect J) φ) (fun _ => 0) :=
    ⟨Passage.weak_zero (translation_projection v₁ J φ h l),
      limit_test u₁ (defect_ct J) h l⟩
  have b : Transfer (test u₁ (torque J) φ) (fun t => workAt m₁ Y₁ Y₂ Y φ t*deriv τ t) :=
    ⟨projected v₁ h l j,limit_test u₁ (torque_ct J) h l⟩
  have f := (((a.add (b.scale (3*mean))).add
    (small_sq u₁ (normal_ct J) h l)).multiply (inverse_limit v₁)).scale (-1)
  apply f.congr
  · intro n t i
    rw [finite_eq u₁ J n i,scaled,velocity_zero u₁ J n t i h l]
    simp only [invMass]
    ring
  exact Eventually.of_forall fun t => by unfold residualWork;ring

end Angular

end

/-! ## Velocity in the recovered stress variables -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T D r z : ℝ} {p : Flow T K M}

open Complex (I)
namespace Angular
open Oscillation.Rotor.Moments Testing Label.ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Cohort ps c}
  {B : ℝ} {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

open Equation Average Oscillation.Rotor
variable {A₁ : Mark → ℝ} {f g W₁ W₂ : ℝ → ℝ}
variable {J : Projection} {Y U : ℝ → ℝ → ℝ}

def regularR (τ m₁ : ℝ → ℝ) (Y₁ Y₂ Y : ℝ → ℝ → ℝ) (s x : ℝ) :=
  -3*mean*deriv τ s/m₁ s*Planar.rad (fieldX m₁ Y₁ Y₂ s) (fieldY m₁ Y₁ Y₂ s) x*deriv (Y s) x

theorem tested (v₁ : Limit u₁ τ m₁ Y₁ Y₂) (h : Continuous φ) (l : Periodic φ)
    (j : AxisChoice J Y (fieldX m₁ Y₁ Y₂) (fieldY m₁ Y₁ Y₂)) :
    Transfer (fun n t => pair φ (finiteR u₁ J n t))
      (fun t => pair φ (regularR τ m₁ Y₁ Y₂ Y t)) := by
  refine (regular_passage v₁ h l j).congr (fun _ _ _ => rfl) (Eventually.of_forall fun s => ?_)
  rw [residualWork,workAt,pair,pair,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [testWeight,regularR,amplitude,Planar.rad,Phase.Time.radius,Real.sq_sqrt (Real.sqrt_nonneg _)]
  ring

theorem rad_cap {σ : ℕ → ℝ} (v₁ : Visit u₁ τ m₁ Y₁ Y₂ σ s D) (x : ℝ) :
    Planar.rad (fieldX m₁ Y₁ Y₂ s) (fieldY m₁ Y₁ Y₂ s) x≤M := by
  have a := v₁.convergence.1.conv.tendsto_at x
  have b := v₁.convergence.2.conv.tendsto_at x
  apply le_of_tendsto (((a.pow 2).add (b.pow 2)).sqrt)
  refine Eventually.of_forall fun n => ?_
  have i := v₁.seq n
  let w := frameAt u₁ first n (σ n) i
  let z := frameAt u₁ second n (σ n) i
  have r : w.Aligned z := agree _ _ _ ((u₁.base n).bounds (u₁.small n) ((ps n).within i)) _
  have l : u₁.W first n (σ n)=w.raw :=
    (slice (u₁.smooth n) (u₁.base n) (u₁.small n) first ((ps n).within i)).raw
  have t : u₁.W second n (σ n)=z.raw :=
    (slice (u₁.smooth n) (u₁.base n) (u₁.small n) second ((ps n).within i)).raw
  change √(Planar.N (u₁.W first n (σ n) x) (u₁.W second n (σ n) x))≤M
  rw [l,t,r.square]
  exact upper_stress (ps n) ((ps n).within i)
    ((path (u₁.smooth n)).index ((ps n).phys (σ n)) x)

end Angular

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.projected
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.positive_mass
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.inverse_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.small_sq
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.regular_passage
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.tested
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.rad_cap
