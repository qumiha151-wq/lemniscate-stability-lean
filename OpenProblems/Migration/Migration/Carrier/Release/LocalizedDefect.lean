import Migration.Carrier.Release.DoubleDivision

/-! # Uniform inverse-period gain in both coefficient norms -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Release
open Departure Modulation Evolution Wiener
variable {Y : ℝ → ℝ → ℂ} {A B a b t r δ : ℝ} {N : ℤ} {j : ℕ}
  (D : Branch) (d : RegularOn Y (Icc A B)) (w : Modulation.Cyclic Y)
  {F : Room → ℂ} (h : Pattern (Icc A B) δ F)
variable (g : Range A B a b N δ r) {x : ℝ}

variable (c : Control Y (Icc A B) δ)


def tested (L : TestFunction) (H : ℝ → ℝ → ℂ) (N : ℤ) (r : ℝ) : Field a b :=
  fun y =>
    let q := node (N:ℝ)⁻¹ r y.1 y.2
    (L q (fields H y.1 y.2) : ℂ) - L q 0

variable {L : TestFunction} (u : SmoothTest (Icc A B) δ L)
  (z : ∀ {r t y : ℝ}, |r| ≤ 1/4 → t ≤ 0 → y ∈ Icc A B → ∀ v x,
    diffTest D Y L ((0,r,window t,y),v,x) = 0)

include c w u z
theorem tested_eq (s : Range A B a b N δ r) :
    tested (a:=a) (b:=b) L (release D Y (N:ℝ)⁻¹ r) N r =
      (((N:ℝ)⁻¹:ℝ):ℂ) • read (trace (N:ℝ)⁻¹ r (changeKernel D Y L)) := by
  funext y
  have p := y.1.property
  let q := node (N:ℝ)⁻¹ r y.1 y.2
  have f : fields (release D Y (N:ℝ)⁻¹ r) y.1 y.2 =
      (sizeAt q:ℂ) • jetFields (height D Y) q :=
    trace_fields (height_pattern D c.base w δ) s p y.2
  have e : tested (a:=a) (b:=b) L (release D Y (N:ℝ)⁻¹ r) N r y = (diffTest D Y L q : ℂ) := by
    simp only [tested,f,diffTest,q,Complex.ofReal_sub]
  rw [e,show diffTest D Y L q = _ from
    double_factor D w c u s.small (s.time p) (s.slow p) s.scale y.2
      (z s.small (s.time p) (s.slow p) _ _)]
  simp only [Pi.smul_apply,read,trace,changeKernel,coeffTime,Complex.ofReal_mul,
    smul_eq_mul,mul_assoc]

theorem tested_bound (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {a b N r}, Range A B a b N δ r →
      Local N j (tested (a:=a) (b:=b) L (release D Y (N:ℝ)⁻¹ r) N r)
        (r^2*C*(N:ℝ)⁻¹) := by
  obtain ⟨C,v,o⟩ := (change_pattern D w c u).localized j
  refine ⟨C,v,?_⟩
  intro a b N r p
  rw [tested_eq D w c u z p]
  have i : 0 ≤ (N:ℝ)⁻¹ := inv_nonneg.mpr (by exact_mod_cast p.n.le)
  have e := (o p).smul (((N:ℝ)⁻¹:ℝ):ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg i,mul_comm] at e
  exact e

omit c w u z

def gain (Y H : ℝ → ℝ → ℂ) (N : ℤ) : Field a b := fun y =>
  let u := CellFourier.point N y.1 y.2
  let P := expanded Y u
  (Wiener.Polynomial.evaluate Y u (P + fields H y.1 y.2) : ℂ) -
    Wiener.Polynomial.evaluate Y u P

theorem gain_eq (Y H : ℝ → ℝ → ℂ) (N : ℤ) (r : ℝ) :
    gain (a:=a) (b:=b) Y H N = tested (probe Y) H N r := by
  funext y
  have l : CellFourier.point N y.1 y.2 = cellAt (node (N:ℝ)⁻¹ r y.1 y.2) := rfl
  simp only [gain,tested,l,probe,add_zero]

include c w in
theorem gain_bound (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {a b N r}, Range A B a b N δ r →
      Local N j (gain (a:=a) (b:=b) Y (release D Y (N:ℝ)⁻¹ r) N)
        (r^2*C*(N:ℝ)⁻¹) := by
  obtain ⟨C,l,m⟩ := tested_bound D w c (probe_test w c)
    (fun s t p v x => frozen_diffTest D c.base w s p t v x) j
  refine ⟨C,l,?_⟩
  intro a b N r p
  rw [gain_eq _ _ _ r]
  exact m p

end Release

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Release.tested_eq
#print axioms MigrationGeometry.Carrier.Release.tested_bound
#print axioms MigrationGeometry.Carrier.Release.gain_eq
#print axioms MigrationGeometry.Carrier.Release.gain_bound
