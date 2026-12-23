import Migration.Carrier.WaveFlow.CurrentDerivative

/-! # The true density residual and a positive branch on an enlarged compact set -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Patch
variable (S : Patch) {l h q : ℝ}

theorem density_time (hl : |l|≤S.δ) (hq : q∈S.K) (h : ℝ) (hr : r<0) (x : ℝ) :
    HasDerivAt (fun s => val (S.V (l,h,q)) s x)
      (deriv (val (S.A.transport (S.amp l q)) r) x +
        h*(deriv (val (flux (S.data l q) (S.correction l q)) r) x + val (S.data l q 8) r x)) r := by
  have a := (S.valid hl hq).1
  rw [funext (S.A.transport_value a hr.le)]
  simp only [V,corrected,baseField,linearField,val,map_add,Graph.sc_view]
  exact (a.1.density_time hr x).add ((dv_r (S.data l q) (S.correction l q) hr x).const_mul h)

theorem derivative_rem (F : Field) (l h q r x : ℝ) :
    deriv (val (rem F l h q) r) x = deriv (val (F (l,h,q)) r) x -
      deriv (val (F (l,0,q)) r) x - h*deriv (val (dh F (l,0,q)) r) x := by
  have a (v : Waves) : HasDerivAt (val v r) (deriv (val v r) x) x :=
    (jet_deriv 0 (-r) x v).differentiableAt.hasDerivAt
  apply HasDerivAt.deriv
  change HasDerivAt (fun y => val (rem F l h q) r y) _ _
  simp only [rem,val,map_sub,Graph.sc_view]
  exact ((a _).sub (a _)).sub ((a _).const_mul h)

namespace Ratio
variable {S} {d : Field} {ε : ℝ} (p : S.Ratio d ε)
include p

theorem density_remainder (hl : |l|≤ε) (hq : q∈interior S.K) (h : ℝ) (hr : r<0) (x : ℝ) :
    massRem S.β (S.current d) l h q r x = deriv (fun s => val (S.V (l,h,q)) s x) r -
      deriv (val (S.current d (l,h,q)) r) x - h*val (massJet S.β (S.current d) (l,h,q)) r x := by
  have i := interior_subset hq
  have w : val (dh (S.current d) (l,0,q)) r = val (flux (S.data l q) (S.correction l q)) r :=
    funext fun y => (val_h (p.current_small.smooth l hl 0 (by simp) q i) r y).unique
      (p.current_h hl hq r y)
  rw [massRem,derivative_rem,w,funext (p.current_zero hl i hr.le),
    p.current_source hl hq hr.le,(S.density_time (hl.trans p.le) i h hr x).deriv]
  ring

theorem density_bound :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤ε → ∀ h : ℝ, |h|≤1 → ∀ q ∈ interior S.K,
      ∀ r : ℝ, r<0 → ∀ x,
        |deriv (fun s => val (S.V (l,h,q)) s x) r - deriv (val (S.current d (l,h,q)) r) x -
          h*val (massJet S.β (S.current d) (l,h,q)) r x| ≤ C * |l| * h^2*decayFactor r := by
  obtain ⟨C,b,g⟩ := p.current_small.mass_remainder S.run.compact p.pos S.run.b
  refine ⟨C,b,fun l hl h hh q hq r hr x => ?_⟩
  rw [←p.density_remainder hl hq h hr x]
  exact g l hl h hh q (interior_subset hq) r hr.le x

end Ratio
end Patch
end Slow

end

/-! ## A common domain for both residuals with the positive square root -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Patch
variable (S : Patch) {l h q : ℝ}

structure Positive (d : Field) (ε : ℝ) : Prop extends S.Ratio d ε where
  half : ∀ l : ℝ, |l|≤ε → ∀ h : ℝ, |h|≤1 → ∀ q ∈ S.K, ∀ r : ℝ, r≤0 → ∀ x : ℝ,
    |val (S.V (l,h,q)) r x| ≤ 1/2

theorem positive_patch : ∃ d ε, S.Positive d ε := by
  obtain ⟨d,a,p⟩ := S.construct_ratio
  obtain ⟨C,c,e⟩ := S.V_small.bound S.run.compact S.run.pos
  have i := p.pos
  let b := min a ((1/2)/C)
  have j : b≤a := min_le_left ..
  refine ⟨d,b,⟨⟨lt_min i (by positivity),j.trans p.le,p.small.restrict j,
    fun l hl => p.equation l (hl.trans j)⟩,?_⟩⟩
  intro l hl h hh q hq r hr x
  have z : decayFactor r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  apply (at_bound hr _ x).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) z).trans
  apply (e l (hl.trans (j.trans p.le)) h hh q hq).trans
  rw [mul_comm]
  exact (le_div_iff₀ c).mp (hl.trans (min_le_right ..))

theorem prepare (A : Pattern) {D β : ℝ → ℝ} (a : ContDiff ℝ ∞ D) (b : ContDiff ℝ ∞ β)
    {K : Set ℝ} (k : IsCompact K) :
    ∃ (S : Patch) (d : Field) (ε : ℝ), S.A=A ∧ S.D=D ∧ S.β=β ∧ K ⊆ interior S.K ∧ S.Positive d ε := by
  obtain ⟨U,δ,h⟩ := execute A a b (k.cthickening (r:=1))
  let S : Patch := ⟨A,D,β,U,Metric.cthickening 1 K,δ,h⟩
  obtain ⟨d,ε,p⟩ := S.positive_patch
  exact ⟨S,d,ε,rfl,rfl,rfl,(Metric.self_subset_thickening zero_lt_one K).trans
    (Metric.thickening_subset_interior_cthickening _ _),p⟩

namespace Positive
variable {S} {d : Field} {ε : ℝ} (p : S.Positive d ε)
include p

theorem mass_pos (hl : |l|≤ε) (hh : |h|≤1) (hq : q∈S.K) (hr : r≤0) (x : ℝ) :
    0 < 1+val (S.V (l,h,q)) r x := by
  linarith [(abs_le.mp (p.half l hl h hh q hq r hr x)).1]

theorem root (hl : |l|≤ε) (hh : |h|≤1) (hq : q∈S.K) (hr : r≤0) (x : ℝ) :
    Real.sqrt (1+2*val (strain d (l,h,q)) r x) = 1+val (d (l,h,q)) r x := by
  have a : 0 < 1+val (d (l,h,q)) r x := by
    rw [p.toRatio.ratio_exact hl hh hq]
    exact div_pos (p.mass_pos hl hh hq hr x) (by positivity)
  rw [←Real.sqrt_sq a.le]
  congr 1
  simp only [val,strain,map_add,Graph.sc_view,view_times]
  ring

end Positive
end Patch
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.density_time
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Ratio.density_bound
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.prepare
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.root
