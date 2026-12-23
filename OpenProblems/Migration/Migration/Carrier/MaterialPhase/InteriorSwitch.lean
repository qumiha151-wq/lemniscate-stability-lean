import Migration.Carrier.MaterialPhase.CorrectedHistory

/-! # Keep the complete switching estimates on smooth interior time slices -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MaterialPhase

section
open Correction SlowHeat
variable {Φ : Correction.Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open MaterialPhase.Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}
open Orbit NormalFlow EvenHeat
variable {A : Correction.Setup} {v : Correction.Path} {C N κ : ℝ} {p : ℕ}
variable {ε : ℝ}

def Closed (U : ℝ → ℝ → ℝ) :=
  ContinuousOn (Function.uncurry U) (Iic (0:ℝ) ×ˢ univ)

theorem Closed.at_time (c : Closed U) (b : t≤0) : Continuous (U t) :=
  c.comp_continuous (continuous_const.prodMk continuous_id') (fun _ => ⟨b,mem_univ _⟩)

theorem Closed.uniform (c : Closed U)
    (s : ∀ t≤0, Function.Periodic (U t) (2*π)) (e : 0<ε) :
    ∀ᶠ t in 𝓝[<] (0:ℝ), ∀ q : ℝ, |U t q-U 0 q|≤ε := by
  have d := (isCompact_Icc (a:=(-1:ℝ)) (b:=0) |>.prod
    (isCompact_Icc (a:=0) (b:=2*π))).uniformContinuousOn_of_continuous
      (c.mono (fun _ w => ⟨w.1.2,mem_univ _⟩))
  obtain ⟨δ,l,r⟩ := Metric.uniformContinuousOn_iff.mp d ε e
  apply mem_nhdsLT_iff_exists_Ioo_subset.mpr
  refine ⟨max (-1) (-δ),max_lt (by norm_num) (neg_neg_of_pos l),?_⟩
  intro t b q
  obtain ⟨u,w⟩ := max_lt_iff.mp b.1
  have i : t<0 := b.2
  obtain ⟨x,z,h⟩ := ((s _ i.le).sub (s 0 le_rfl)).exists_mem_Ico (by positivity) q 0
  rw [zero_add] at z
  have xk := Ico_subset_Icc_self z
  have g := r (t,x) ⟨⟨u.le,i.le⟩,xk⟩ (0,x) ⟨⟨by norm_num,le_rfl⟩,xk⟩
    (by simp [Prod.dist_eq,abs_of_neg i,l]; linarith)
  rw [Real.dist_eq] at g
  simpa only [Pi.sub_apply] using (show |(U t - U 0) q| ≤ ε from
    (congrArg abs h).trans_le g.le)

structure ClosedJets (Φ : Correction.Fields) : Prop where
  height : Closed Φ.y
  slope : Closed Φ.z
  bend : Closed Φ.zq

namespace Chart.Sound
variable (h : Sound Φ)
include h

theorem period_y (b : t≤0) : Function.Periodic (Φ.y t) (2*π) := by
  obtain ⟨_,w⟩ := (h.valid.2 t b).2.2.2
  exact fun a => (oval_eq (w.period a)).2

theorem period_z (b : t≤0) : Function.Periodic (Φ.z t) (2*π) := by
  rw [show Φ.z t = deriv (Φ.y t) from (funext fun x => (h.laws.slope _ b x).deriv).symm]
  intro q
  rw [←deriv_comp_add_const,show (fun y => Φ.y t (y+2*π)) = Φ.y t from funext (h.period_y b)]

theorem period_zq (b : t≤0) : Function.Periodic (Φ.zq t) (2*π) := by
  rw [show Φ.zq t = deriv (Φ.z t) from (funext fun x => (h.laws.bend _ b x).deriv).symm]
  intro q
  rw [←deriv_comp_add_const,show (fun y => Φ.z t (y+2*π)) = Φ.z t from funext (h.period_z b)]

end Chart.Sound

end

/-! ## Preserve the two spatial error budgets at a strictly interior reference time -/

section
open Correction SlowHeat
variable {Φ : Correction.Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open MaterialPhase.Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}
open Orbit NormalFlow EvenHeat
variable {A : Correction.Setup} {v : Correction.Path} {C N κ : ℝ} {p : ℕ}
variable {ε : ℝ}
namespace Chart.Sound
variable (h : Sound Φ)
include h

theorem slope_eq (b : t≤0) : deriv (Φ.y t) = Φ.z t :=
  funext fun x => (h.laws.slope _ b x).deriv

theorem bend_eq (b : t≤0) : iteratedDeriv 2 (Φ.y t) = Φ.zq t := by
  rw [iteratedDeriv_succ,iteratedDeriv_one,h.slope_eq b]
  exact funext fun x => (h.laws.bend _ b x).deriv

theorem two (d : ClosedJets Φ) (b : t≤0) : ContDiff ℝ 2 (Φ.y t) := by
  apply (contDiff_succ_iff_deriv (n:=1)).mpr
  refine ⟨fun x => (h.laws.slope _ b x).differentiableAt,by simp,?_⟩
  rw [h.slope_eq b,contDiff_one_iff_deriv]
  refine ⟨fun x => (h.laws.bend _ b x).differentiableAt,?_⟩
  rw [show deriv (Φ.z t) = Φ.zq t from funext fun x => (h.laws.bend _ b x).deriv]
  exact d.bend.at_time b

theorem two_limit (d : ClosedJets Φ) (e : 0<ε) :
    ∀ᶠ t in 𝓝[<] (0:ℝ), ∀ j≤2, ∀ q : ℝ, |iteratedDeriv j (Φ.y t - Φ.y 0) q| ≤ ε := by
  filter_upwards [eventually_mem_nhdsWithin,
    d.height.uniform (fun _ b => h.period_y b) e,
    d.slope.uniform (fun _ b => h.period_z b) e,
    d.bend.uniform (fun _ b => h.period_zq b) e] with t b y z a
  intro j k q
  have r := (show t<0 from b).le
  have w : (j:WithTop ℕ∞) ≤ 2 := by exact_mod_cast k
  rw [iteratedDeriv_sub ((h.two d r).of_le w).contDiffAt ((h.two d le_rfl).of_le w).contDiffAt]
  interval_cases j
  · simpa using y q
  · simpa only [iteratedDeriv_one,h.slope_eq r,h.slope_eq le_rfl] using z q
  · rw [h.bend_eq r,h.bend_eq le_rfl]
    exact a q

theorem errors_near (d : ClosedJets Φ) (n : 1≤N) (c : 0<C) (p : ℕ) (κ : ℝ) :
    ∀ᶠ t in 𝓝[<] (0:ℝ), Errors (Φ.y t - Φ.y 0) C p N κ := by
  have e : 0<Correction.low C p N κ :=
    mul_pos (mul_pos c (loss_pos n _)) (radius_pos (zero_lt_one.trans_le n) _)
  filter_upwards [eventually_mem_nhdsWithin,h.two_limit d e] with t b k
  refine ⟨(h.two d (show t<0 from b).le).sub (h.two d le_rfl),fun j l q => (k j l q).trans ?_⟩
  rw [charge]
  split
  · exact le_rfl
  · exact low_le_high n c.le p κ

end Chart.Sound

end

/-! ## A smooth interior switching slice with the full terminal expansion and a shrinking past -/

section
open Correction SlowHeat
variable {Φ : Correction.Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open MaterialPhase.Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}
open Orbit NormalFlow EvenHeat
variable {A : Correction.Setup} {v : Correction.Path} {C N κ : ℝ} {p : ℕ}
variable {ε : ℝ}
open SlowHeat.Parameters EvenHeat.Background

def endError (v : Correction.Path) (q : ℝ) := (v 0 q).Y

theorem at_zero (A : Correction.Setup) (v : Correction.Path) :
    (Correction.total A v).y 0 = past A.F A.S A.N A.κ A.J 0 + endError v := by
  rw [curve_eq]
  simp [scale]
  rfl

theorem near_target (F : Pulse.Family) (a : 0<κ) (b : κ≤1/10000) (c : 0≤C) (p : ℕ) :
    ∀ᶠ m : ℕ in atTop, Even m → ∀ A : Correction.Setup, A.F=F → A.N=m → A.κ=κ →
      A.S.m=count m → ∀ v : Correction.Path, Weighted A v C p → RegularCorrection A v →
      ClosedJets (Correction.total A v) → Errors (endError v) C p m κ →
      ∀ᶠ τ in 𝓝[<] (0:ℝ), Shrinking (flow (Correction.total A v) τ) 0 ∧
        ∃ G, Target F A.S m κ ((Correction.total A v).y τ) G := by
  have r : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [r.eventually (weighted_safe F a c p),
    eventually_target F a b (show 0≤C+1 by linarith) p] with m w t
  intro u A f n k i v x z d e
  have s := w A f n k v x
  have h := (z.interior s).toSound
  have l : 1≤(m:ℝ) := n ▸ A.large
  filter_upwards [eventually_mem_nhdsWithin,h.errors_near d l zero_lt_one p κ] with τ j v₁
  refine ⟨z.shrinking s j,?_⟩
  have q := t.2 u A.S i A.J _ (e.add v₁)
  have y : past F A.S m κ A.J 0 + (endError v +
      ((Correction.total A v).y τ - (Correction.total A v).y 0)) =
      (Correction.total A v).y τ := by
    have o := at_zero A v
    rw [f,n,k] at o
    rw [←add_assoc,←o,add_comm,sub_add_cancel]
  rw [y] at q
  exact ⟨_,q⟩

end

end MaterialPhase

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MaterialPhase.Closed.uniform
#print axioms MigrationGeometry.Carrier.MaterialPhase.Chart.Sound.period_zq
#print axioms MigrationGeometry.Carrier.MaterialPhase.Chart.Sound.two_limit
#print axioms MigrationGeometry.Carrier.MaterialPhase.Chart.Sound.errors_near
#print axioms MigrationGeometry.Carrier.MaterialPhase.near_target
