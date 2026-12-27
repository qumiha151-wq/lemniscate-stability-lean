import LengthGrowth.LongChords.MarkedConcentration

/-! # Spatially dependent continuous averages on the quartic orbit -/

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

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar Oscillation.Rotor.Modes
open ForceTest (Mark)
variable {R₀ W₁ W₂ : ℝ → ℝ}
  {δ : ℝ} {e₁ m₂ : ℕ → ℝ} {w v₂ : ∀ n,Axis c K (e₁ n) (m₂ n)}

namespace Marks

abbrev PhasePoint := ℝ × ℝ

def point (t : ℝ) : PhasePoint := (orbit t,Oscillation.Rotor.momentum t)
theorem point_ct : Continuous point := cont.prodMk
  (continuous_iff_continuousAt.mpr fun t => (deriv_momentum t).continuousAt)
theorem point_loop : Function.Periodic point Oscillation.Rotor.period := by
  intro t
  exact Prod.ext (periodic t) (vel_periodic t)
def orbitSet := point '' Icc 0 Oscillation.Rotor.period
theorem compact : IsCompact orbitSet := isCompact_Icc.image point_ct
theorem in_set (t) : point t ∈ orbitSet := by
  obtain ⟨n,j,_⟩ := existsUnique_sub_zsmul_mem_Ico length t 0
  rw [zero_add] at j
  exact ⟨_,Ico_subset_Icc_self j,point_loop.sub_zsmul_eq n⟩

def phaseAt (a : Axis c K ε m) (x : ℝ) : PhasePoint := (a.u x/a.root x,a.p x/a.root x^2)
theorem phase_ct (a : Axis c K ε m) : Continuous (phaseAt a) :=
  (a.cu.div a.root_ct (fun x => (a.root_pos x).ne')).prodMk
    (a.cp.div (a.root_ct.pow 2) (fun x => pow_ne_zero _ (a.root_pos x).ne'))

theorem phase_mem (a : Axis c K ε m) (x) : phaseAt a x∈orbitSet := by
  obtain ⟨φ,_,d,e,_⟩ := a.arclengthState.phase
  have h : phaseAt a x=point (φ (prim a.g x)) := by
    change (a.orbitValue (fun u _ => u) x,a.orbitValue (fun _ v => v) x)=_
    rw [←a.signal_eq,←a.signal_eq,Modes.signal,Modes.signal,d,e]
    rfl
  rw [h]
  exact in_set _

def avg (H : PhasePoint → ℝ) := (∫ t in 0..Oscillation.Rotor.period,H (point t))/Oscillation.Rotor.period
def centered {H : PhasePoint → ℝ} (h : Continuous H) :
    Centered (fun u v => H (u,v)-avg H) where
  Q := prim (fun t => H (point t)-avg H)
  primitive := prime ((h.comp point_ct).sub continuous_const)
  ct := (h.sub continuous_const)
  loop := by
    have k : Function.Periodic (fun t => H (point t)-avg H) Oscillation.Rotor.period := by
      intro x
      simp only [point_loop x]
    intro x
    rw [←sub_eq_zero,←by_prim (show Continuous (fun t => H (point t)-avg H) from (h.comp point_ct).sub continuous_const),
      k.intervalIntegral_add_eq x 0,zero_add]
    erw [intervalIntegral.integral_sub ((h.comp point_ct).intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,sub_zero,avg,
      mul_div_cancel₀ _ length.ne',sub_self]

theorem avg_ct {H : ℝ → PhasePoint → ℝ} (h : Continuous (Function.uncurry H)) :
    Continuous (fun s => avg (H s)) := by
  have t : Continuous (fun z : ℝ × ℝ => H z.1 (point z.2)) :=
    h.comp (continuous_fst.prodMk (point_ct.comp continuous_snd))
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun s t => H s (point t)) t 0 Oscillation.Rotor.period).div_const _

theorem fixed_centered (p : Slices w m R₀) {H : PhasePoint → ℝ} (h : Continuous H)
    (j : Continuous φ) :
    Tendsto (fun n => ∫ x, φ x*((w n).g x*(H (phaseAt (w n) x)-avg H)) ∂clockVol)
      atTop (𝓝 0) := by
  have t := (p.centered (centered h)).test (fixed j)
  simp only [pair,mul_zero,integral_zero,intervalIntegral.integral_of_le zero_le_one] at t
  exact t

end Marks

end Balance
end Material
end Recovery

end

/-! ## Localization of a continuous orbit test in the material coordinate -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar Oscillation.Rotor.Modes
open ForceTest (Mark)
variable {R₀ W₁ W₂ : ℝ → ℝ}
  {δ : ℝ} {e₁ m₂ : ℕ → ℝ} {w v₂ : ∀ n,Axis c K (e₁ n) (m₂ n)}

namespace Marks


variable {H₂ : ℝ → PhasePoint → ℝ} {H₃ : ℕ → ℝ → PhasePoint → ℝ}

theorem weights_near (i : 0<δ) :
    ∃ s : Finset ℝ, ∃ p : ℝ → ℝ → ℝ,
      (∀ y,Continuous (p y)) ∧ (∀ x,(∑ y ∈ s,p y x)=1) ∧
      ∀ x∈Icc (0:ℝ) 1,∀ y∈s,0≤p y x ∧ y∈Icc (0:ℝ) 1 ∧ (p y x=0 ∨ dist x y<δ) := by
  classical
  obtain ⟨S,j,k,h⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).finite_cover_balls i
  let s := k.toFinset
  let a (y x : ℝ) := max 0 (δ-dist (trim x) y)
  let D (x : ℝ) := ∑ y ∈ s,a y x
  have c (y) : Continuous (a y) :=
    continuous_const.max (continuous_const.sub (trim_ct.dist continuous_const))
  have d : Continuous D := continuous_finsetSum s (fun _ _ => c _)
  have r (x) : 0<D x := by
    obtain ⟨y,e⟩ := mem_iUnion.mp (h (trim_mem x))
    obtain ⟨z,b⟩ := mem_iUnion.mp e
    exact Finset.sum_pos' (fun _ _ => le_max_left _ _)
      ⟨y,k.mem_toFinset.mpr z,lt_max_of_lt_right (sub_pos.mpr (Metric.mem_ball.mp b))⟩
  refine ⟨s,fun y x => a y x/D x,fun y => (c y).div d (fun x => (r x).ne'),?_,?_⟩
  · intro x
    rw [←Finset.sum_div]
    exact div_self (r x).ne'
  intro x v y u
  refine ⟨div_nonneg (le_max_left _ _) (r x).le,j (k.mem_toFinset.mp u),?_⟩
  by_cases q : dist x y < δ
  · exact Or.inr q
  left
  simp only [a,trim_eq v,max_eq_left (sub_nonpos.mpr (le_of_not_gt q)),zero_div]

theorem freeze (h : Continuous (Function.uncurry H₂)) (i : 0<ε) :
    ∃ s : Finset ℝ, ∃ p : ℝ → ℝ → ℝ,(∀ y,Continuous (p y)) ∧
      ∀ x∈Icc (0:ℝ) 1,∀ z∈orbitSet,|H₂ x z - ∑ y ∈ s,p y x*H₂ y z|≤ε := by
  have u := ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod compact).uniformContinuousOn_of_continuous
    h.continuousOn
  obtain ⟨δ,b,r⟩ := Metric.uniformContinuousOn_iff.mp u ε i
  obtain ⟨s,p,c,k,l⟩ := weights_near b
  refine ⟨s,p,c,?_⟩
  intro x j z e
  have t : H₂ x z = ∑ y ∈ s,p y x*H₂ x z := by rw [←Finset.sum_mul,k,one_mul]
  rw [t,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ y ∈ s, |p y x * H₂ x z - p y x * H₂ y z| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ s,p y x*ε := by
      apply Finset.sum_le_sum
      intro y a
      obtain ⟨m,v,o⟩ := l x j y a
      rcases o with q|q
      · simp [q]
      have w : dist (x,z) (y,z)<δ := by rw [Prod.dist_eq,dist_self];exact max_lt q b
      have d : dist (H₂ x z) (H₂ y z)<ε := r (x:=(x,z)) (y:=(y,z)) (Set.mk_mem_prod j e) (Set.mk_mem_prod v e) w
      rw [←mul_sub,abs_mul,abs_of_nonneg m,←Real.dist_eq]
      exact mul_le_mul_of_nonneg_left d.le m
    _ = ε := by rw [←Finset.sum_mul,k,one_mul]

end Marks

end Balance
end Material
end Recovery

end

/-! ## Spatially varying centered modes -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar Oscillation.Rotor.Modes
open ForceTest (Mark)
variable {R₀ W₁ W₂ : ℝ → ℝ}
  {δ : ℝ} {e₁ m₂ : ℕ → ℝ} {w v₂ : ∀ n,Axis c K (e₁ n) (m₂ n)}

namespace Marks


variable {H₂ : ℝ → PhasePoint → ℝ} {H₃ : ℕ → ℝ → PhasePoint → ℝ}

def liftTest (a : Axis c K ε m) (H : ℝ → PhasePoint → ℝ) (x : ℝ) :=
  a.g x*H x (phaseAt a x)
theorem lift_ct (a : Axis c K ε m) (h : Continuous (Function.uncurry H₂)) :
    Continuous (liftTest a H₂) := a.cg.mul (h.comp (continuous_id.prodMk (phase_ct a)))

theorem lift_close (a : Axis c K ε m) {H₄ : ℝ → PhasePoint → ℝ}
    (h : Continuous (Function.uncurry H₂)) (l : Continuous (Function.uncurry H₄))
    (r : 0≤δ) (b : ∀ x∈Icc (0:ℝ) 1,∀ z∈orbitSet,|H₂ x z-H₄ x z|≤δ) :
    dist (∫ x,liftTest a H₂ x ∂clockVol) (∫ x,liftTest a H₄ x ∂clockVol) ≤ δ*K := by
  have i : Integrable (liftTest a H₂) clockVol := ((lift_ct a h).intervalIntegrable 0 1).1
  have j : Integrable (liftTest a H₄) clockVol := ((lift_ct a l).intervalIntegrable 0 1).1
  have k : Integrable a.g clockVol := (a.cg.intervalIntegrable 0 1).1
  rw [Real.dist_eq,←integral_sub i j]
  refine abs_integral_le_integral_abs.trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left a.length r)
  rw [integral_one,←integral_const_mul]
  apply integral_mono_ae (i.sub j).abs (k.const_mul δ)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x m
  change |a.g x*H₂ x (phaseAt a x)-a.g x*H₄ x (phaseAt a x)|≤δ*a.g x
  rw [←mul_sub,abs_mul,abs_of_nonneg (a.pg' x).le,mul_comm]
  exact mul_le_mul_of_nonneg_right (b x (Ioc_subset_Icc_self m) _ (phase_mem a x)) (a.pg' x).le

theorem centered_sum (v : Slices w m R₀) (h : Continuous (Function.uncurry H₂))
    (s : Finset ℝ) {p : ℝ → ℝ → ℝ} (c : ∀ y,Continuous (p y)) :
    Tendsto (fun n => ∫ x,liftTest (w n) (fun x z =>
      ∑ y ∈ s,p y x*(H₂ y z-avg (H₂ y))) x ∂clockVol) atTop (𝓝 0) := by
  have j (y) : Continuous (H₂ y) := h.comp (continuous_const.prodMk continuous_id)
  let U (y : ℝ) (n : ℕ) (x : ℝ) :=
    p y x*((w n).g x*(H₂ y (phaseAt (w n) x)-avg (H₂ y)))
  have i (y n) : Integrable (U y n) clockVol :=
    ((c y).mul ((w n).cg.mul (((j y).comp (phase_ct (w n))).sub
      continuous_const))).intervalIntegrable 0 1 |>.1
  have t := tendsto_finsetSum (f:=fun y n => ∫ x,U y n x ∂clockVol) (a:=fun _ => 0)
    s (fun y _ => fixed_centered v (j y) (c y))
  rw [Finset.sum_const_zero] at t
  apply t.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [←integral_finsetSum s (fun y _ => i y n)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [liftTest,Finset.mul_sum,U]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem variable_centered (v : Slices w m R₀) (h : Continuous (Function.uncurry H₂)) :
    Tendsto (fun n => ∫ x,liftTest (w n) (fun x z => H₂ x z-avg (H₂ x)) x ∂clockVol)
      atTop (𝓝 0) := by
  have c : Continuous (Function.uncurry fun x z => H₂ x z-avg (H₂ x)) :=
    h.sub ((avg_ct h).comp continuous_fst)
  apply Metric.tendsto_nhds.mpr
  intro ε i
  have u := zero_lt_one.trans_le (w 0).large
  let δ := ε / 2 / K
  have d : 0<δ := by unfold δ; positivity
  obtain ⟨s,p,b,l⟩ := freeze c d
  have f : Continuous (Function.uncurry fun x z =>
      ∑ y ∈ s,p y x*(H₂ y z-avg (H₂ y))) := by
    apply continuous_finsetSum
    intro y _
    exact ((b y).comp continuous_fst).mul
      ((h.comp (continuous_const.prodMk continuous_snd)).sub continuous_const)
  filter_upwards [Metric.tendsto_nhds.mp (centered_sum v h s b) _ (half_pos i)] with n k
  have e := lift_close (w n) c f d.le l
  rw [show δ*K=ε/2 from div_mul_cancel₀ _ u.ne'] at e
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt e k).trans_eq (add_halves ε))

end Marks

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.phase_mem
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.fixed_centered
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.freeze
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.variable_centered
