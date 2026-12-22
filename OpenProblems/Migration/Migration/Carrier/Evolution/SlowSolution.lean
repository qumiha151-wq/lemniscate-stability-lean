import Migration.Carrier.Evolution.ConvolutionGain

/-! # Sum all slow modes in a fixed spectral channel -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d a b σ ν t s : ℝ} {c : ℝ × ℝ → ℝ} {n : ℤ}
  {f : ℝ → ℂ} {k : ℕ} {M : ℤ → ℝ}
variable {x : ℤ → Data a b} {y : ℤ → Paths a b} {δ : ℝ}
namespace Rate
variable (h : Rate c A B d) (g : Clock A B a b σ)

def solve (ν : ℝ) (x : ℤ → Data a b) : ℤ → Paths a b :=
  combine (fun n => ⇑(h.entry g ν n)) x

def product (ν : ℝ) (x : ℤ → Data a b) : ℤ → Paths a b :=
  combine (fun n => ⇑(h.productEntry g ν n)) x

theorem responses (ν : ℝ) (s : OrderSum wt k x) :
    (∀ n, HasSum (fun i => h.entry g ν (n-i) (x i)) (h.solve g ν x n)) ∧
    (∀ n, HasSum (fun i => h.productEntry g ν (n-i) (x i)) (h.product g ν x n)) ∧
    OrderSum wt k (h.solve g ν x) ∧ OrderSum wt k (h.product g ν x) := by
  obtain ⟨M,p,u⟩ := h.common k
  obtain ⟨l,t,_⟩ := combine_bound p s (fun n => ⇑(h.entry g ν n))
    (fun n => (u g ν n).1.point)
  obtain ⟨w,v,_⟩ := combine_bound p s (fun n => ⇑(h.productEntry g ν n))
    (fun n => (u g ν n).2.point)
  exact ⟨fun n => (l n).hasSum,fun n => (w n).hasSum,t,v⟩

theorem solve_zero (ν : ℝ) (s : OrderSum wt k x) (n : ℤ) :
    h.solve g ν x n ⟨start ν a b,start_in ν g.le⟩ = 0 := by
  obtain ⟨_,_,u⟩ := h.common 0
  have v := (ContinuousMap.evalCLM ℂ (M := ℂ) ⟨start ν a b,start_in ν g.le⟩).hasSum
    ((h.responses g ν s).1 n)
  exact v.unique (hasSum_zero.congr_fun fun i => (u g ν (n-i)).1.zero g.le _)

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.responses
#print axioms MigrationGeometry.Carrier.Evolution.Rate.solve_zero
