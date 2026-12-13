import Migration.ScalarPath

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle



/-- Real angular signals represented with one copy of each positive mode. -/
structure Harmonic where
  dc : ℝ
  c : ℤ → ℂ

namespace Harmonic

def render (u : Harmonic) (S : Finset ℤ) (x : ℝ) := u.dc + 2*(factor S u.c x).re
def plus (u v : Harmonic) : Harmonic := ⟨u.dc+v.dc,fun k => u.c k + v.c k⟩
def times (u : Harmonic) (r : ℝ) : Harmonic := ⟨r*u.dc,fun k => (r:ℂ)*u.c k⟩
def collect {n : ℕ} (f : Fin n → Harmonic) : Harmonic :=
  ⟨∑ j, (f j).dc, fun k => ∑ j, (f j).c k⟩

theorem plus_eval (u v : Harmonic) (S : Finset ℤ) (x : ℝ) :
    (u.plus v).render S x = u.render S x + v.render S x := by
  simp only [render,plus,factor,add_mul,Finset.sum_add_distrib,Complex.add_re]
  ring

theorem times_eval (u : Harmonic) (r : ℝ) (S : Finset ℤ) (x : ℝ) :
    (u.times r).render S x = r*u.render S x := by
  have eq : factor S (u.times r).c x = (r:ℂ) * factor S u.c x := by
    simp only [times,factor,Finset.mul_sum,mul_assoc]
  rw [render,eq,render]
  simp only [times,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem collect_eval {n : ℕ} (f : Fin n → Harmonic) (S : Finset ℤ) (x : ℝ) :
    (collect f).render S x = ∑ j, (f j).render S x := by
  have eq : factor S (collect f).c x = ∑ j, factor S (f j).c x := by
    simp only [collect,factor,Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [render,eq,Complex.re_sum,Finset.sum_add_distrib,Finset.mul_sum]
  rfl

variable {n : ℕ} (a b : Harmonic) (t : Fin n → Harmonic)

def blend (h s : ℝ) : Harmonic :=
  ((a.times (s/h)).plus (b.times (1-s/h))).plus
    (collect fun j => (t j).times (pathWeight j.val (1-2*s/h)))

theorem blend_eval (S : Finset ℤ) {g : List (ℝ → ℝ)}
    (v : Fin g.length → Harmonic) (rep : ∀ j, g.get j = (v j).render S) (h s x : ℝ) :
    path h (a.render S) (b.render S) g s x = (a.blend b v h s).render S x := by
  simp only [path,blend,plus_eval,times_eval,collect_eval,rep]

theorem weight {u : ℝ} (hu : u ∈ Icc (-1) 1) (j : ℕ) : |pathWeight j u| ≤ 2 := by
  have c : |pathCheb (j+2) u| ≤ 1 := by
    have b := pathCheb_cos (j+2) (Real.arccos u)
    rw [Real.cos_arccos hu.1 hu.2] at b
    rw [b]
    exact Real.abs_cos_le_one _
  have y : |if j % 2 = 0 then (1:ℝ) else u| ≤ 1 := by
    split
    · norm_num
    · exact abs_le.mpr hu
  exact (abs_sub _ _).trans ((add_le_add c y).trans (by norm_num))

end Harmonic


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Harmonic.plus_eval
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Harmonic.times_eval
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Harmonic.collect_eval
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Harmonic.blend_eval
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Harmonic.weight
