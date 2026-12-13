import Migration.ContinuationUnique
import Migration.ContinuationGlobal
import Migration.ContinuationMean

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open GeometricRate

/-- A common physical solution containing every finite native solution
from the same initial phase. -/
structure CompleteOrbit (γ : ℝ → ℂ) (r : ℝ) (f : ℝ → ℝ)
    (X : ℝ → ℝ → ℂ) (A : ℝ → ℝ → ℝ) : Prop where
  motion : ∀ T : ℝ, 0<T → ElasticSlab γ T X A
  realize : ∀ {h : ℝ} {θ : ℝ → ℝ → ℝ}, 0<h → PhasePath h θ → θ 0=f →
    ∀ u ∈ Icc 0 h, X (runTime r θ u) = nativeX (γ 0) r θ u

/-- Uniqueness lets us use arbitrary independent launches to cover all
physical times. Every native path, even one obtained separately, agrees. -/
theorem complete_orbit {γ : ℝ → ℂ} (perγ : Function.Periodic γ period)
    {r : ℝ} (hr : 0<r) {f : ℝ → ℝ} (pf : Function.Periodic f period)
    (sf : ContDiff ℝ ∞ f) (vel : ∀ s, HasDerivAt γ ((r:ℂ)*direction (f s)) s) :
    ∃ X A, CompleteOrbit γ r f X A := by
  obtain ⟨h₀,hh₀,launch⟩ := uniform_launch (norm_nonneg (realData f pf sf))
  obtain ⟨φ,p,init⟩ := launch f pf sf le_rfl
  have v (s : ℝ) : HasDerivAt γ ((r:ℂ)*direction (φ 0 s)) s := by rw [init]; exact vel s
  have cl : ClosedAngle r (φ 0) := by
    simpa only [ClosedAngle,density,metric_launch] using p.closed_start perγ v
  have step (n : ℕ) : ∃ (h : ℝ) (θ : ℝ → ℝ → ℝ), 0<h ∧ PhasePath h θ ∧
      θ 0=f ∧ (n:ℝ)<runTime r θ h := by
    obtain ⟨h,θ,le,q,eq,reached⟩ := p.extend hh₀ hr cl (show 0<(n:ℝ)+1 by positivity)
    exact ⟨h,θ,hh₀.trans_le le,q,(eq 0 ⟨le_rfl,hh₀.le⟩).trans init,
      lt_of_lt_of_le (lt_add_one _) reached⟩
  choose h θ pos path start reach using step
  have v₀ (n : ℕ) (s : ℝ) : HasDerivAt γ ((r:ℂ)*direction (θ n 0 s)) s := by
    rw [start]; exact vel s
  choose c hc slab _ using fun n => (path n).canonical (pos n) perγ hr (v₀ n)
  let H (n : ℕ) := runTime r (θ n) (h n)
  let Y (n : ℕ) := mapX γ r (θ n) (c n)
  let B (n : ℕ) := mapA r (θ n) (c n)
  have cover (T : ℝ) : ∃ n : ℕ, T < H n := by
    obtain ⟨n,hn⟩ := exists_nat_gt T
    exact ⟨n,hn.trans (reach n)⟩
  have same (n m : ℕ) (_ : n ≤ m) (t : ℝ) (ht : t ∈ Icc 0 (H n)) (hu : t ∈ Icc 0 (H m)) :
      Y m t = Y n t ∧ B m t = B n t :=
    ((path n).canonical_unique (path m) ((start n).trans (start m).symm)
      hr (hc n) (hc m) γ ht hu).2
  obtain ⟨X,A,all,agree⟩ := slab_union (H:=H) (X:=Y) (A:=B) slab same cover
  refine ⟨X,A,all,?_⟩
  intro k ψ hk q initial u hu
  have vv (s : ℝ) : HasDerivAt γ ((r:ℂ)*direction (ψ 0 s)) s := by
    rw [initial]; exact vel s
  obtain ⟨d,hd,_,_⟩ := q.canonical hk perγ hr vv
  let t := runTime r ψ u
  have ht : 0≤t := (runTime_zero r ψ).symm.trans_le (q.clock_mono r hu.1)
  obtain ⟨n,hn⟩ := cover t
  have tk : t ∈ Icc 0 (runTime r ψ k) := ⟨ht,q.clock_mono r hu.2⟩
  have tn : t ∈ Icc 0 (H n) := ⟨ht,hn.le⟩
  have x := (q.canonical_unique (path n) (initial.trans (start n).symm) hr hd (hc n) γ tk tn).2.1
  have inv : d t = u := (q.clock_strict hr).injective (hd.read t tk).2
  apply ((agree n t tn).1.trans x).trans
  change nativeX (γ 0) r ψ (d t) = _
  rw [inv]

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.complete_orbit
