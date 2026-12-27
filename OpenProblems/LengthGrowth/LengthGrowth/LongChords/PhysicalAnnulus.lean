import LengthGrowth.LongChords.PhysicalFrame

/-! # Uniform Frenet bounds from the geometric annulus -/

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

variable (p : Flow T K M)

def curveAt (t) := p.shape.regularPositionAt (le_max_left 0 t)
def dataAt (t : ℝ) : Sample p.shape.period (scale K) := sample (curveAt p t) p.zoom

def allowance (M : ℝ) := 1+2*M+M^2

structure Annular (p : Flow T K M) (c : ℝ) : Prop where
  pos : 0<c
  low : c≤1
  length : ∀ t∈Icc 0 T,c≤p.size t
  floor : ∀ t∈Icc 0 T,∀ x∈Icc 0 p.shape.period,
    c*K^2≤‖stress (p.shape.position t) x‖

def Ready (K c M : ℝ) := scale K≤1/2 ∧ 4*scale K*allowance M≤c^4

theorem cost (i : 0≤t) : (dataAt p t).diss=p.loss t := by
  rw [dataAt,diss]
  change p.shape.dissipation (max 0 t)/K^3=_
  rw [max_eq_right i]
  rfl

theorem len (i : 0≤t) : (dataAt p t).len=p.size t := by
  rw [dataAt,length]
  change p.size (max 0 t)=_
  rw [max_eq_right i]

theorem regularized (i : 0≤t) :
    (dataAt p t).density.mass=p.energy t+(scale K)^2*p.size t := by
  rw [dataAt,mass]
  change p.energy (max 0 t)+_ * p.size (max 0 t)=_
  rw [max_eq_right i]

variable {p : Flow T K M}

theorem Annular.interval (a : Annular p c) (i : t∈Icc 0 T) (x) :
    Phase.Time.radius (bend (dataAt p t).u x) ((dataAt p t).p x) ∈ Icc c M := by
  rw [dataAt,radius]
  change ‖stress (p.shape.position (max 0 t)) x‖/K^2∈_
  rw [max_eq_right i.1]
  let g := p.shape.regularPositionAt i.1
  obtain ⟨j,w,_⟩ := existsUnique_sub_zsmul_mem_Ico p.shape.period_pos x 0
  rw [zero_add] at w
  have l := Ico_subset_Icc_self w
  have h : Function.Periodic (stress (p.shape.position t)) p.shape.period :=
    stress_periodic g.smooth g.regular g.periodic
  rw [←h.sub_zsmul_eq j]
  have e := pow_pos p.zoom 2
  exact ⟨(le_div_iff₀ e).mpr (a.floor t i _ l),(div_le_iff₀ e).mpr (p.envelope t i _ l)⟩

end Geometry
end Label
end Material
end Recovery

end

/-! ## One set of constants for the geometric sequence -/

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

variable {p : Flow T K M}

theorem Annular.bounds (a : Annular p c) (h : Ready K c M) (i : t∈Icc 0 T) :
    (dataAt p t).Bounds c (Sample.budget c (allowance M)) := by
  have b := p.bd
  have k := p.zoom
  have l : p.size t≤M := (div_le_iff₀ k).mpr (p.length t i)
  have s : scale K≤1 := h.1.trans (by norm_num)
  have r : 1+M≤allowance M := by unfold allowance;nlinarith
  have j : M≤allowance M := (le_add_of_nonneg_left zero_le_one).trans r
  have q (x) := pow_le_pow_left₀ (show 0≤Phase.Time.radius (bend (dataAt p t).u x)
      ((dataAt p t).p x) by unfold Phase.Time.radius;positivity) (a.interval i x).2 2
  have y (x) : bend (dataAt p t).u x≤M := by
    have z := q x
    rw [Phase.Time.radius,Real.sq_sqrt (by positivity)] at z
    exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _)) z) b.le
  refine Sample.bounds _ a.pos a.low ((le_add_of_nonneg_right b.le).trans r)
    s h.2 ?_ ?_ ?_ (fun x => (y x).trans j) ?_ (fun x => (a.interval i x).1)
  · rw [len _ i.1]
    exact ⟨a.length t i,l.trans j⟩
  · rw [regularized _ i.1]
    have m : 0<scale K := by unfold scale;positivity
    have g := mul_le_mul_of_nonneg_left l (sq_nonneg (scale K))
    have v := mul_le_mul_of_nonneg_right (pow_le_one₀ m.le s (n:=2)) b.le
    unfold allowance
    linarith only [p.bounded i,v,g,b]
  · intro x
    apply le_trans _ r
    have e := y x
    unfold bend at e
    nlinarith only [e,sq_abs ((dataAt p t).u x),sq_nonneg (|(dataAt p t).u x|-1)]
  · intro x
    apply le_trans _ j
    have z := q x
    rw [Phase.Time.radius,Real.sq_sqrt (by positivity)] at z
    apply le_of_sq_le_sq _ b.le
    rw [sq_abs]
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) z

theorem ready {k : ℕ → ℝ} (l : Tendsto k atTop atTop) (pc : 0<c) (M : ℝ) :
    ∀ᶠ n in atTop, Ready (k n) c M := by
  have i : Tendsto (fun n => scale (k n)) atTop (𝓝 0) := by
    simp only [scale,one_div]
    exact ((tendsto_pow_atTop (by norm_num : (2:ℕ)≠0)).comp l).inv_tendsto_atTop
  have j : Tendsto (fun n => 4*scale (k n)*allowance M) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (i.const_mul 4).mul_const (allowance M)
  exact (i.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
    (j.eventually (ge_mem_nhds (pow_pos pc 4)))

end Geometry
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.cost
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.len
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.regularized
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Annular.interval
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Annular.bounds
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.ready
